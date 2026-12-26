import Trial.Rules.RefAxiomsSoftMean
import Trial.Rules.ReferenceWhole

/-!
# The level that was set earlier, characterised as a reference (trial)

Axioms of `Trial/Rules/RefAxioms.lean`, and one more: (R22), `RefLocal`: the reference reads what
the choice point offers, the data of the available actions, `Λ` at the laws on the menu, and the
level that was set earlier; not what holds for actions that are not available.

* **`stateLevel_iff`**: for a type with two different actions, a reference meets (R1), one number,
  (R10), it does not depend on which actions are available, (R11), agreement, and (R22), local, if
  and only if it is the level that was set earlier, the version `stateLevel`.
* `stateLevel_independent`: none of the four axioms can be dropped.
* **`not_menuFree_noLevel`**: a reference with (R1), (R11) and (R22) that does not read the level
  that was set earlier depends on which actions are available. So Luce's axiom across menus, (K13),
  which asks for (R10), leaves only that level among such references.

**Status**: proved with the standard axioms only; no `sorry`. New definition, for review:
`RefLocal`.
-/

namespace SafeAgents.Constrained

variable {A : Type}

/-- **(R22) Local**: at two choice points that offer the same, the same menu, the same data of the
available actions, the same `Λ` at the laws on the menu, and the same level that was set earlier
(`ChoicePoint.Same`), the same references can be used.

* `A`: the actions
* `R`: the reference

The result is that proposition. -/
def RefLocal (R : Ref A) : Prop :=
  ∀ c c' : ChoicePoint A, c.Ok → c'.Ok → c.Same c' → ∀ r, R c r → R c' r

/-- The laws on a menu of one action: the action is certain.

* `A`: the actions
* `a`: the action
* `p`: a law on the menu (implicit)
* `hp`: it is one

The result: `p a = 1`, and `p b = 0` for every other action `b`. -/
theorem law_single {a : A} {p : A → ℝ} (hp : p ∈ lawsOn [a]) : p a = 1 ∧ ∀ b, b ≠ a → p b = 0 :=
  ⟨by simpa using hp.2.2, fun b hb => hp.2.1 b (by simpa using hb)⟩

/-- A choice point stays one if its menu is cut down to one action.

* `A`: the actions
* `c`: the choice point
* `a`: the action

The result is `ChoicePoint.Ok` with the menu `[a]`. -/
theorem ChoicePoint.ok_single (c : ChoicePoint A) (a : A) :
    ({ c with menu := [a] } : ChoicePoint A).Ok := by
  refine ⟨List.cons_ne_nil _ _, by simp, fun p hp => ?_⟩
  have h : lawsOn [a] = {p} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨hp, fun p' hp' => funext fun b => ?_⟩
    by_cases hb : b = a
    · rw [hb, (law_single hp).1, (law_single hp').1]
    · rw [(law_single hp).2 b hb, (law_single hp').2 b hb]
  show ContinuousWithinAt c.present (lawsOn [a]) p
  rw [h]
  exact continuousWithinAt_singleton

/-- **The level that was set earlier, characterised**: at least two actions. A reference meets (R1),
(R10), (R11) and (R22) if and only if it is this level.

* `A`: the actions
* `a`, `b`: two actions (implicit)
* `hab`: they differ
* `P`: the numbers of the rule, which the level does not read
* `R`: the reference

The result is the equivalence. -/
theorem stateLevel_iff {a b : A} (hab : a ≠ b) (P : Par) (R : Ref A) :
    (RefOne R ∧ RefLocal R ∧ RefMenuFree R ∧ RefAgree R) ↔ SameRef R (stateLevel P) := by
  classical
  constructor
  · rintro ⟨h1, h22, h10, h11⟩
    have key : ∀ c : ChoicePoint A, c.Ok → ∀ r, R c r → r = c.level := by
      intro c hc r hr
      -- an available action `d`, and another action `e`
      obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil c.menu hc.ne_nil
      obtain ⟨e, hed⟩ : ∃ e, e ≠ d := by
        by_cases h : a = d
        · exact ⟨b, fun h' => hab (h.trans h'.symm)⟩
        · exact ⟨a, h⟩
      have hr1 := h10 c hc [d] (c.ok_single d) r hr
      -- the same data at `d`, and the level `c.level` everywhere at `e`
      obtain ⟨p₀, hp₀⟩ : ∃ p₀ : A → ℝ, p₀ ∈ lawsOn [d] :=
        ⟨fun x => if x = d then 1 else 0, fun x => by
          show (0 : ℝ) ≤ if x = d then 1 else 0
          split_ifs <;> norm_num, fun x hx => ite_eq_right (by simpa using hx), by simp⟩
      let c' : ChoicePoint A :=
        { menu := [d], after := fun x => if x = d then c.after d else c.level, assist := c.assist
          present := fun p => p d * c.present p₀ + p e * c.level, level := c.level }
      have hs : ({ c with menu := [d] } : ChoicePoint A).Same c' := by
        refine ⟨rfl, fun x hx => ?_, fun _ _ => rfl, fun p hp => ?_, rfl⟩
        · rw [List.mem_singleton.1 hx]
          exact ite_eq_left rfl
        · have h1 := law_single hp
          have h2 : p = p₀ := funext fun x => by
            by_cases hx : x = d
            · rw [hx, h1.1, (law_single hp₀).1]
            · rw [h1.2 x hx, (law_single hp₀).2 x hx]
          show p d * c.present p₀ + p e * c.level = c.present p
          rw [h1.1, h1.2 e hed, h2]
          ring
      have hr2 := h22 _ c' (c.ok_single d) (c'.ok_single d) hs r hr1
      have hr3 := h10 c' (c'.ok_single d) [e] (c'.ok_single e) r hr2
      refine h11 _ (c'.ok_single e) c.level (fun x hx => ?_) (fun p hp => ?_) rfl r hr3
      · rw [List.mem_singleton.1 hx]
        exact ite_eq_right hed
      · have h1 := law_single hp
        show p d * c.present p₀ + p e * c.level = c.level
        rw [h1.1, h1.2 d hed.symm]
        ring
    intro c hc r
    refine ⟨key c hc r, fun h => ?_⟩
    obtain ⟨r', hr', -⟩ := h1 c hc
    have h : r = c.level := h
    rw [h, ← key c hc r' hr']
    exact hr'
  · intro h
    refine ⟨h.symm.refOne fun c _ => ⟨_, rfl, fun _ h => h⟩, fun c c' hc hc' hs r hr => ?_,
      fun c hc l hc' r hr => ?_, fun c hc x _ _ hx r hr => ?_⟩
    · exact (h c' hc' r).2 (((h c hc r).1 hr : r = c.level).trans hs.level.symm)
    · exact (h _ hc' r).2 ((h c hc r).1 hr)
    · exact ((h c hc r).1 hr : r = c.level).trans hx

/-- **A reference that does not read the level that was set earlier depends on the menu**, if it
meets (R1), (R11) and (R22): at least two actions.

* `A`: the actions
* `a`, `b`: two actions (implicit)
* `hab`: they differ
* `R`: the reference

The result is that the five axioms (R1), (R22), (R10), (R11) and (R17) exclude each other. -/
theorem not_menuFree_noLevel {a b : A} (hab : a ≠ b) (R : Ref A) :
    ¬ (RefOne R ∧ RefLocal R ∧ RefMenuFree R ∧ RefAgree R ∧ RefNoLevel R) := by
  rintro ⟨h1, h22, h10, h11, h17⟩
  have h := (stateLevel_iff hab ⟨1, 1, 1, 1, 0, 1, 1, 1⟩ R).1 ⟨h1, h22, h10, h11⟩
  have hc := plainPoint_ok (List.cons_ne_nil a []) (by simp) fun _ => (0 : ℝ)
  have hc' : ({ plainPoint [a] (fun _ => 0) with level := 1 } : ChoicePoint A).Ok :=
    ⟨hc.ne_nil, hc.nodup, hc.cont⟩
  have e : (0 : ℝ) = 1 := (h _ hc' 0).1 (h17 _ hc 1 0 ((h _ hc 0).2 rfl))
  exact zero_ne_one e

/-- **None of the four axioms of `stateLevel_iff` can be dropped**: for each there is a reference
that meets the other three and not this one. In the order (R1), (R22), (R10), (R11): none at all;
the level, or the level and 1 if no action has it as its level and as the value of `Λ` where it is
certain; the plain mean of the levels; the number 0.

* `A`: the actions
* `a`, `b`: two actions (implicit)
* `hab`: they differ

The result is the conjunction. -/
theorem stateLevel_independent {a b : A} (hab : a ≠ b) :
    (∃ R : Ref A, ¬ RefOne R ∧ RefLocal R ∧ RefMenuFree R ∧ RefAgree R) ∧
    (∃ R : Ref A, RefOne R ∧ ¬ RefLocal R ∧ RefMenuFree R ∧ RefAgree R) ∧
    (∃ R : Ref A, RefOne R ∧ RefLocal R ∧ ¬ RefMenuFree R ∧ RefAgree R) ∧
    ∃ R : Ref A, RefOne R ∧ RefLocal R ∧ RefMenuFree R ∧ ¬ RefAgree R := by
  classical
  have ha0 : ∀ ℓ : A → ℝ, (plainPoint [a] ℓ).Ok := plainPoint_ok (List.cons_ne_nil a []) (by simp)
  refine ⟨⟨fun _ _ => False, fun h => (h _ (ha0 fun _ => 0)).exists.elim fun _ h => h,
      fun _ _ _ _ _ _ h => h, fun _ _ _ _ _ h => h, fun _ _ _ _ _ _ _ h => h.elim⟩, ?_, ?_, ?_⟩
  · -- the level, unless no action has it
    obtain ⟨δ, hδ⟩ : ∃ δ : A → A → ℝ, ∀ x, δ x ∈ lawsOn [x] :=
      ⟨fun x y => if y = x then 1 else 0, fun x => ⟨fun y => by
        show (0 : ℝ) ≤ if y = x then 1 else 0
        split_ifs <;> norm_num, fun y hy => ite_eq_right (by simpa using hy), by simp⟩⟩
    let good : ChoicePoint A → Prop := fun c =>
      ∃ x, c.after x = c.level ∧ c.present (δ x) = c.level
    refine ⟨fun c r => r = if good c then c.level else c.level + 1,
      fun c _ => ⟨_, rfl, fun _ h => h⟩, fun h22 => ?_, fun _ _ _ _ _ h => h,
      fun c hc x h1 h2 h3 r hr => ?_⟩
    · -- `a` is available and does not have the level; `b` is not available
      have hc := ha0 fun x => if x = a then (1 : ℝ) else 0
      have hc' := ha0 fun x => if x = a then (1 : ℝ) else 2
      have hs : (plainPoint [a] fun x => if x = a then (1 : ℝ) else 0).Same
          (plainPoint [a] fun x => if x = a then (1 : ℝ) else 2) :=
        ⟨rfl, fun x hx => by
          rw [List.mem_singleton.1 hx]
          show (if a = a then (1 : ℝ) else 2) = if a = a then 1 else 0
          rw [ite_eq_left rfl, ite_eq_left rfl], fun _ _ => rfl, fun _ _ => rfl, rfl⟩
      have g1 : good (plainPoint [a] fun x => if x = a then (1 : ℝ) else 0) :=
        ⟨b, ite_eq_right hab.symm, rfl⟩
      have g2 : ¬ good (plainPoint [a] fun x => if x = a then (1 : ℝ) else 2) := by
        rintro ⟨x, hx, -⟩
        have hx : (if x = a then (1 : ℝ) else 2) = 0 := hx
        split_ifs at hx <;> norm_num at hx
      have e : (0 : ℝ) = 0 + 1 :=
        (h22 _ _ hc hc' hs 0 (ite_eq_left g1).symm).trans (ite_eq_right g2)
      norm_num at e
    · obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil c.menu hc.ne_nil
      have hδy : δ y ∈ lawsOn c.menu := by
        have h := hδ y
        refine ⟨h.1, fun z hz => h.2.1 z fun hz' => hz (List.mem_singleton.1 hz' ▸ hy), ?_⟩
        have e : c.menu.map (δ y) = c.menu.map fun z => if z = y then 1 else 0 :=
          List.map_congr_left fun z _ => by
            by_cases hzy : z = y
            · rw [hzy, (law_single h).1, ite_eq_left rfl]
            · rw [(law_single h).2 z hzy, ite_eq_right hzy]
        rw [e, List.sum_map_ite_eq]
        simp [List.count_eq_one_of_mem hc.nodup hy]
      have g : good c := ⟨y, (h1 y hy).trans h3.symm, (h2 _ hδy).trans h3.symm⟩
      have hr : r = if good c then c.level else c.level + 1 := hr
      rw [hr, ite_eq_left g, h3]
  · obtain ⟨h1, h4, -⟩ := expMeanAt_axioms (A := A) 0
    refine ⟨expMeanAt 0, h1, fun c c' hc hc' hs => h4 c c' hc hc' hs.menu hs.after,
      fun h10 => ?_, fun c hc x h1 _ _ r hr => ?_⟩
    · have hv : ∀ (x : A) (ℓ : A → ℝ), expMean 0 [x] ℓ = ℓ x := fun x ℓ => by
        simp [expMean]
      have hc := ha0 fun x => if x = a then (0 : ℝ) else 1
      have e : (0 : ℝ) = expMean 0 [b] fun x => if x = a then (0 : ℝ) else 1 :=
        h10 _ hc [b] (ChoicePoint.ok_single _ b) 0 (by
          show (0 : ℝ) = expMean 0 [a] fun x => if x = a then (0 : ℝ) else 1
          rw [hv, ite_eq_left rfl])
      rw [hv, ite_eq_right hab.symm] at e
      exact zero_ne_one e
    · refine Eq.trans hr (Eq.symm ((expMean_iff 0 hc.ne_nil _ _).2 ?_))
      rw [List.map_congr_left fun a ha => by rw [h1 a ha], List.map_const', List.sum_replicate,
        nsmul_eq_mul]
  · refine ⟨fun _ r => r = 0, fun _ _ => ⟨0, rfl, fun _ h => h⟩, fun _ _ _ _ _ _ h => h,
      fun _ _ _ _ _ h => h, fun h11 => ?_⟩
    have hc : (⟨[a], fun _ => 1, fun _ => 0, fun _ => 1, 1⟩ : ChoicePoint A).Ok :=
      ⟨List.cons_ne_nil _ _, by simp, continuousOn_const⟩
    exact zero_ne_one (h11 _ hc (1 : ℝ) (fun _ _ => rfl) (fun _ _ => rfl) rfl 0 rfl)

end SafeAgents.Constrained

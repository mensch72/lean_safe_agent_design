import Trial.Rules.RefAxioms
import Trial.Rules.ReferenceFacts

/-!
# References that read levels only, as functions of the menu and the levels (trial)

Tools for the characterisations of the soft maximum and of the soft mean
(`Trial/Rules/RefAxiomsSoftMax.lean`, `Trial/Rules/RefAxiomsSoftMean.lean`).

* `LevelMap R Φ`: the reference `R` is the function `Φ` of the menu and of the levels on it. By
  `exists_levelMap` there is such a function if `R` meets (R1) and (R4).
* What each axiom says of `Φ`: `LevelMap.names`, `LevelMap.perm`, `LevelMap.shift`, `LevelMap.mono`,
  `LevelMap.strict`, `LevelMap.twoSteps`, `LevelMap.groups`; `LevelMap.pair`: the reference of two
  actions does not depend on which two they are.
* `SameRef.refOne` and its kin: an axiom that holds for a reference holds for every reference that
  is the same at the choice points with `ChoicePoint.Ok`.

**Status**: proved with the standard axioms only; no `sorry`. New definitions: `plainPoint`,
`LevelMap`, devices of the proof.
-/

namespace SafeAgents.Constrained

variable {A : Type}

/-! ### Choice points -/

/-- A choice point with a given menu and given levels; everything else is 0.

* `A`: the actions
* `l`: the menu
* `ℓ`: the levels after the actions

The result is the choice point. -/
def plainPoint (l : List A) (ℓ : A → ℝ) : ChoicePoint A := ⟨l, ℓ, fun _ => 0, fun _ => 0, 0⟩

/-- The laws of a choice point hold for `plainPoint`.

* `A`: the actions
* `l`: the menu
* `hl`, `hn`: it is not empty, and no action is listed twice
* `ℓ`: the levels

The result is `ChoicePoint.Ok`. -/
theorem plainPoint_ok {l : List A} (hl : l ≠ []) (hn : l.Nodup) (ℓ : A → ℝ) :
    (plainPoint l ℓ).Ok := ⟨hl, hn, continuousOn_const⟩

/-- A shifted choice point meets `ChoicePoint.Ok`.

* `A`: the actions
* `c`: the choice point
* `hc`: it meets `ChoicePoint.Ok`
* `δ`: the shift

The result is `(c.shift δ).Ok`. -/
theorem ChoicePoint.Ok.shift {c : ChoicePoint A} (hc : c.Ok) (δ : ℝ) : (c.shift δ).Ok :=
  ⟨hc.ne_nil, hc.nodup, hc.cont.add continuousOn_const⟩

/-- A renamed choice point meets `ChoicePoint.Ok`.

* `A`: the actions
* `c`: the choice point
* `hc`: it meets `ChoicePoint.Ok`
* `σ`: the new names
* `l`: the menu in the new names, in any order
* `hl`: `l` is the renamed menu, up to its order

The result is `(c.rename σ l).Ok`. -/
theorem ChoicePoint.Ok.rename {c : ChoicePoint A} (hc : c.Ok) (σ : A ≃ A) {l : List A}
    (hl : l.Perm (c.menu.map σ)) : (c.rename σ l).Ok := by
  refine ⟨fun h => ?_, hl.nodup_iff.2 (hc.nodup.map σ.injective), ?_⟩
  · have h1 : l = [] := h
    rw [h1] at hl
    exact hc.ne_nil (List.map_eq_nil_iff.1 (List.nil_perm.1 hl))
  · have hf : Continuous fun (p : A → ℝ) (a : A) => p (σ a) :=
      continuous_pi fun a => continuous_apply (σ a)
    refine hc.cont.comp hf.continuousOn fun p hp => ⟨fun a => hp.1 _, fun a ha => hp.2.1 _ ?_, ?_⟩
    · intro h
      obtain ⟨b, hb, e⟩ := List.mem_map.1 (hl.mem_iff.1 h)
      exact ha (σ.injective e ▸ hb)
    · have h := hp.2.2
      rw [show (c.rename σ l).menu = l from rfl, (hl.map p).sum_eq, List.map_map] at h
      exact h

/-- Two different actions can be renamed to two other different ones.

* `A`: the actions
* `a`, `b`, `c`, `d`: the actions (implicit)
* `hab`, `hcd`: `a ≠ b` and `c ≠ d`

The result is a one-to-one renaming with `a ↦ c` and `b ↦ d`. -/
theorem exists_equiv_two {a b c d : A} (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ σ : A ≃ A, σ a = c ∧ σ b = d := by
  classical
  refine ⟨(Equiv.swap a c).trans (Equiv.swap (Equiv.swap a c b) d), ?_, ?_⟩
  · have h1 : c ≠ Equiv.swap a c b := fun h =>
      hab ((Equiv.swap a c).injective (by rw [Equiv.swap_apply_left]; exact h))
    rw [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h1 hcd]
  · rw [Equiv.trans_apply, Equiv.swap_apply_left]

/-! ### The function behind a reference -/

/-- **The reference `R` is the function `Φ` of the menu and of the levels on it.**

* `A`: the actions
* `R`: the reference
* `Φ`: the function

The result is a proposition. -/
structure LevelMap (R : Ref A) (Φ : List A → (A → ℝ) → ℝ) : Prop where
  /-- the reference allows the value of `Φ` and no other number

  * `A`, `R`, `Φ`, `self`: as in `LevelMap`, and the proof of it -/
  eq : ∀ c : ChoicePoint A, c.Ok → ∀ r, R c r ↔ r = Φ c.menu c.after
  /-- `Φ` reads the levels on the menu only

  * `A`, `R`, `Φ`, `self`: as in `eq` -/
  reads : ∀ l, l ≠ [] → l.Nodup → ∀ ℓ ℓ' : A → ℝ, (∀ a ∈ l, ℓ a = ℓ' a) → Φ l ℓ = Φ l ℓ'

/-- **A reference with exactly one value that reads levels only is a function of them.**

* `A`: the actions
* `R`: the reference
* `h1`: (R1)
* `h4`: (R4)

The result is the function. -/
theorem exists_levelMap {R : Ref A} (h1 : RefOne R) (h4 : RefLevels R) : ∃ Φ, LevelMap R Φ := by
  classical
  have h : ∀ (l : List A) (ℓ : A → ℝ),
      ∃ x, l ≠ [] → l.Nodup → ∀ r, R (plainPoint l ℓ) r ↔ r = x := by
    intro l ℓ
    by_cases hl : l ≠ [] ∧ l.Nodup
    · obtain ⟨x, hx, hu⟩ := h1 _ (plainPoint_ok hl.1 hl.2 ℓ)
      exact ⟨x, fun _ _ r => ⟨fun hr => hu r hr, fun hr => hr ▸ hx⟩⟩
    · exact ⟨0, fun h h' => absurd ⟨h, h'⟩ hl⟩
  choose Φ hΦ using h
  have eq : ∀ c : ChoicePoint A, c.Ok → ∀ r, R c r ↔ r = Φ c.menu c.after := fun c hc r => by
    rw [← hΦ _ _ hc.ne_nil hc.nodup r]
    have hp := plainPoint_ok hc.ne_nil hc.nodup c.after
    exact ⟨h4 c _ hc hp rfl (fun _ _ => rfl) r, h4 _ c hp hc rfl (fun _ _ => rfl) r⟩
  refine ⟨Φ, eq, fun l hl hn ℓ ℓ' he => ?_⟩
  have hp := plainPoint_ok hl hn ℓ
  have hp' := plainPoint_ok hl hn ℓ'
  exact (eq _ hp' _).1 (h4 _ _ hp hp' rfl (fun a ha => (he a ha).symm) _ ((eq _ hp _).2 rfl))

namespace LevelMap

variable {R : Ref A} {Φ : List A → (A → ℝ) → ℝ}

/-- the value at a list and at given levels is allowed there.

* `A`, `R`, `Φ`, `h`: the actions, the reference, its function (implicit), and the proof of it
* `l`: the menu (implicit)
* `hl`, `hn`: it is not empty, and no action is listed twice
* `ℓ`: the levels

The result is that `R` allows `Φ l ℓ` at `plainPoint l ℓ`. -/
theorem allowed (h : LevelMap R Φ) {l : List A} (hl : l ≠ []) (hn : l.Nodup) (ℓ : A → ℝ) :
    R (plainPoint l ℓ) (Φ l ℓ) := (h.eq _ (plainPoint_ok hl hn ℓ) _).2 rfl

/-- (R2) for the function.

* `A`, `R`, `Φ`, `h`, `h2`: as in `allowed`, and (R2)
* `l`, `l'`: the menu, and the menu in the new names (implicit)
* `hl`, `hn`: the menu is not empty, and no action is listed twice
* `σ`: the new names
* `hp`: `l'` is the renamed menu, up to its order
* `ℓ`: the levels

The result is that the value is the same. -/
theorem names (h : LevelMap R Φ) (h2 : RefNames R) {l l' : List A} (hl : l ≠ []) (hn : l.Nodup)
    (σ : A ≃ A) (hp : l'.Perm (l.map σ)) (ℓ : A → ℝ) :
    Φ l' (fun a => ℓ (σ.symm a)) = Φ l ℓ := by
  have hc := plainPoint_ok hl hn ℓ
  exact ((h.eq _ (hc.rename σ hp) _).1 (h2 _ hc σ l' hp _ (h.allowed hl hn ℓ))).symm

/-- the order of the menu plays no role, under (R2).

* `A`, `R`, `Φ`, `h`, `h2`, `l`, `l'`, `hl`, `hn`, `ℓ`: as in `names`
* `hp`: `l'` is `l` in another order

The result is that the value is the same. -/
theorem perm (h : LevelMap R Φ) (h2 : RefNames R) {l l' : List A} (hl : l ≠ []) (hn : l.Nodup)
    (hp : l'.Perm l) (ℓ : A → ℝ) : Φ l' ℓ = Φ l ℓ :=
  h.names h2 hl hn (Equiv.refl A) (by simpa using hp) ℓ

/-- (R3) for the function.

* `A`, `R`, `Φ`, `h`, `h3`: as in `allowed`, and (R3)
* `l`, `hl`, `hn`, `ℓ`: as in `allowed`
* `δ`: the shift

The result is that the value rises by `δ`. -/
theorem shift (h : LevelMap R Φ) (h3 : RefShift R) {l : List A} (hl : l ≠ []) (hn : l.Nodup)
    (ℓ : A → ℝ) (δ : ℝ) : Φ l (fun a => ℓ a + δ) = Φ l ℓ + δ := by
  have hc := plainPoint_ok hl hn ℓ
  exact ((h.eq _ (hc.shift δ) _).1 (h3 _ hc δ _ (h.allowed hl hn ℓ))).symm

/-- (R5) for the function.

* `A`, `R`, `Φ`, `h`, `h5`: as in `allowed`, and (R5)
* `l`, `hl`, `hn`: as in `allowed`
* `ℓ`, `ℓ'`: the levels before and after (implicit)
* `hle`: no level on the menu falls

The result is that the value does not fall. -/
theorem mono (h : LevelMap R Φ) (h5 : RefMono R) {l : List A} (hl : l ≠ []) (hn : l.Nodup)
    {ℓ ℓ' : A → ℝ} (hle : ∀ a ∈ l, ℓ a ≤ ℓ' a) : Φ l ℓ ≤ Φ l ℓ' :=
  h5 _ (plainPoint_ok hl hn ℓ) ℓ' hle _ _ (h.allowed hl hn ℓ) (h.allowed hl hn ℓ')

/-- (R5′) for the function.

* `A`, `R`, `Φ`, `h`, `h5`: as in `allowed`, and (R5′)
* `l`, `hl`, `hn`, `ℓ`, `ℓ'`, `hle`: as in `mono`
* `hlt`: some level on the menu rises

The result is that the value rises. -/
theorem strict (h : LevelMap R Φ) (h5 : RefStrict R) {l : List A} (hl : l ≠ []) (hn : l.Nodup)
    {ℓ ℓ' : A → ℝ} (hle : ∀ a ∈ l, ℓ a ≤ ℓ' a) (hlt : ∃ a ∈ l, ℓ a < ℓ' a) : Φ l ℓ < Φ l ℓ' :=
  h5 _ (plainPoint_ok hl hn ℓ) ℓ' hle hlt _ _ (h.allowed hl hn ℓ) (h.allowed hl hn ℓ')

/-- (R6) for the function.

* `A`, `R`, `Φ`, `h`, `h6`: as in `allowed`, and (R6)
* `l`, `m`: the group and the other actions (implicit)
* `z`: the action that stands for the group (implicit)
* `hl`, `hn`, `hz`: the group is not empty, no action is listed twice, `z` is not among the others
* `ℓ`, `ℓ'`: the levels, and those with `z` in the place of the group (implicit)
* `hg`: the level of `z` is the value of the group
* `hm`: the other actions keep their levels

The result is the equality of the two values. -/
theorem twoSteps (h : LevelMap R Φ) (h6 : RefTwoSteps R) {l m : List A} {z : A} (hl : l ≠ [])
    (hn : (l ++ m).Nodup) (hz : z ∉ m) {ℓ ℓ' : A → ℝ} (hg : ℓ' z = Φ l ℓ)
    (hm : ∀ b ∈ m, ℓ' b = ℓ b) : Φ (z :: m) ℓ' = Φ (l ++ m) ℓ := by
  have hnl : l.Nodup := hn.of_append_left
  have hnm : (z :: m).Nodup := List.nodup_cons.2 ⟨hz, hn.of_append_right⟩
  have hlm : l ++ m ≠ [] := fun e => hl (List.append_eq_nil_iff.1 e).1
  exact h6 (plainPoint l ℓ) l m z ℓ' (plainPoint_ok hl hnl ℓ) (plainPoint_ok hlm hn ℓ)
    (plainPoint_ok (List.cons_ne_nil _ _) hnm ℓ) (hg ▸ h.allowed hl hnl ℓ) hm _ _
    (h.allowed hlm hn ℓ) (h.allowed (List.cons_ne_nil _ _) hnm ℓ')

/-- (R7) for the function.

* `A`, `R`, `Φ`, `h`, `h7`: as in `allowed`, and (R7)
* `l`, `m`: the group and the other actions (implicit)
* `hl`, `hn`: the group is not empty, no action is listed twice
* `ℓ`, `ℓ'`: the levels, and those after the replacement (implicit)
* `hg`: every action of the group gets the value of the group
* `hm`: the other actions keep their levels

The result is the equality of the two values. -/
theorem groups (h : LevelMap R Φ) (h7 : RefGroups R) {l m : List A} (hl : l ≠ [])
    (hn : (l ++ m).Nodup) {ℓ ℓ' : A → ℝ} (hg : ∀ a ∈ l, ℓ' a = Φ l ℓ)
    (hm : ∀ b ∈ m, ℓ' b = ℓ b) : Φ (l ++ m) ℓ' = Φ (l ++ m) ℓ := by
  have hnl : l.Nodup := hn.of_append_left
  have hlm : l ++ m ≠ [] := fun e => hl (List.append_eq_nil_iff.1 e).1
  exact h7 (plainPoint l ℓ) l m ℓ' (plainPoint_ok hl hnl ℓ) (plainPoint_ok hlm hn ℓ)
    (fun a ha => (hg a ha) ▸ h.allowed hl hnl ℓ) hm _ _ (h.allowed hlm hn ℓ) (h.allowed hlm hn ℓ')

/-- the value of two actions does not depend on which two they are, under (R2).

* `A`, `R`, `Φ`, `h`, `h2`: as in `names`
* `a`, `b`, `c`, `d`: the two pairs of actions (implicit)
* `hab`, `hcd`: the actions of a pair differ
* `ℓ`, `ℓ'`: the levels of the two pairs (implicit)
* `h1`, `h1'`: the two pairs have the same levels

The result is the equality of the two values. -/
theorem pair (h : LevelMap R Φ) (h2 : RefNames R) {a b c d : A} (hab : a ≠ b) (hcd : c ≠ d)
    {ℓ ℓ' : A → ℝ} (h1 : ℓ' a = ℓ c) (h1' : ℓ' b = ℓ d) : Φ [c, d] ℓ = Φ [a, b] ℓ' := by
  obtain ⟨σ, hσ, hσ'⟩ := exists_equiv_two hab hcd
  have e := h.names h2 (l := [a, b]) (l' := [c, d]) (List.cons_ne_nil _ _) (by simp [hab]) σ
    (by simp [hσ, hσ']) ℓ'
  rw [← e]
  refine h.reads _ (List.cons_ne_nil _ _) (by simp [hcd]) _ _ fun x hx => ?_
  rcases List.mem_pair.1 hx with rfl | rfl
  · rw [← h1, ← hσ, σ.symm_apply_apply]
  · rw [← h1', ← hσ', σ.symm_apply_apply]

end LevelMap

/-! ### The same reference meets the same axioms -/

namespace SameRef

variable {R R' : Ref A}

/-- sameness is symmetric.

* `A`: the actions
* `R`, `R'`: the two references (implicit)
* `h`: they are the same

The result is the sameness in the other order. -/
theorem symm (h : SameRef R R') : SameRef R' R := fun c hc r => (h c hc r).symm

/-- (R1) passes to the same reference.

* `A`, `R`, `R'`, `h`, `h1`: as in `symm`, and (R1) for `R`

The result is (R1) for `R'`. -/
theorem refOne (h : SameRef R R') (h1 : RefOne R) : RefOne R' := fun c hc =>
  (existsUnique_congr (h c hc)).1 (h1 c hc)

/-- (R2) passes to the same reference.

* `A`, `R`, `R'`, `h`, `h2`: as in `symm`, and (R2) for `R`

The result is (R2) for `R'`. -/
theorem refNames (h : SameRef R R') (h2 : RefNames R) : RefNames R' := fun c hc σ l hl r hr =>
  (h _ (hc.rename σ hl) r).1 (h2 c hc σ l hl r ((h c hc r).2 hr))

/-- (R3) passes to the same reference.

* `A`, `R`, `R'`, `h`, `h3`: as in `symm`, and (R3) for `R`

The result is (R3) for `R'`. -/
theorem refShift (h : SameRef R R') (h3 : RefShift R) : RefShift R' := fun c hc δ r hr =>
  (h _ (hc.shift δ) _).1 (h3 c hc δ r ((h c hc r).2 hr))

/-- (R4) passes to the same reference.

* `A`, `R`, `R'`, `h`, `h4`: as in `symm`, and (R4) for `R`

The result is (R4) for `R'`. -/
theorem refLevels (h : SameRef R R') (h4 : RefLevels R) : RefLevels R' :=
  fun c c' hc hc' hm ha r hr => (h c' hc' r).1 (h4 c c' hc hc' hm ha r ((h c hc r).2 hr))

/-- (R5) passes to the same reference.

* `A`, `R`, `R'`, `h`, `h5`: as in `symm`, and (R5) for `R`

The result is (R5) for `R'`. -/
theorem refMono (h : SameRef R R') (h5 : RefMono R) : RefMono R' := fun c hc ℓ hle r r' hr hr' =>
  h5 c hc ℓ hle r r' ((h c hc r).2 hr) ((h _ (hc.withData ℓ c.assist) r').2 hr')

/-- (R5′) passes to the same reference.

* `A`, `R`, `R'`, `h`, `h5`: as in `symm`, and (R5′) for `R`

The result is (R5′) for `R'`. -/
theorem refStrict (h : SameRef R R') (h5 : RefStrict R) : RefStrict R' :=
  fun c hc ℓ hle hlt r r' hr hr' =>
    h5 c hc ℓ hle hlt r r' ((h c hc r).2 hr) ((h _ (hc.withData ℓ c.assist) r').2 hr')

/-- (R6) passes to the same reference.

* `A`, `R`, `R'`, `h`, `h6`: as in `symm`, and (R6) for `R`

The result is (R6) for `R'`. -/
theorem refTwoSteps (h : SameRef R R') (h6 : RefTwoSteps R) : RefTwoSteps R' :=
  fun c l m z ℓ hl hlm hz h0 hm r r' hr hr' =>
    h6 c l m z ℓ hl hlm hz ((h _ hl _).2 h0) hm r r' ((h _ hlm r).2 hr)
      ((h _ (hz.withData ℓ c.assist) r').2 hr')

/-- (R7) passes to the same reference.

* `A`, `R`, `R'`, `h`, `h7`: as in `symm`, and (R7) for `R`

The result is (R7) for `R'`. -/
theorem refGroups (h : SameRef R R') (h7 : RefGroups R) : RefGroups R' :=
  fun c l m ℓ hl hlm h0 hm r r' hr hr' =>
    h7 c l m ℓ hl hlm (fun a ha => (h _ hl _).2 (h0 a ha)) hm r r' ((h _ hlm r).2 hr)
      ((h _ (hlm.withData ℓ c.assist) r').2 hr')

/-- (R8) passes to the same reference.

* `A`, `R`, `R'`, `h`, `h8`: as in `symm`, and (R8) for `R`

The result is (R8) for `R'`. -/
theorem refMore (h : SameRef R R') (h8 : RefMore R) : RefMore R' := fun c hc z hz hc' r r' hr hr' =>
  h8 c hc z hz hc' r r' ((h c hc r).2 hr) ((h _ hc' r').2 hr')

/-- (R8′) passes to the same reference.

* `A`, `R`, `R'`, `h`, `h8`: as in `symm`, and (R8′) for `R`

The result is (R8′) for `R'`. -/
theorem refMoreStrict (h : SameRef R R') (h8 : RefMoreStrict R) : RefMoreStrict R' :=
  fun c hc z hz hc' r r' hr hr' =>
    h8 c hc z hz hc' r r' ((h c hc r).2 hr) ((h _ hc' r').2 hr')

/-- (R9) passes to the same reference.

* `A`, `R`, `R'`, `h`, `h9`: as in `symm`, and (R9) for `R`

The result is (R9) for `R'`. -/
theorem refCopies (h : SameRef R R') (h9 : RefCopies R) : RefCopies R' :=
  fun c hc a ha z hz hc' e e' hΛ r r' hr hr' =>
    h9 c hc a ha z hz hc' e e' hΛ r r' ((h c hc r).2 hr) ((h _ hc' r').2 hr')

end SameRef

end SafeAgents.Constrained

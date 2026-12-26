import Trial.Rules.RefAxiomsSoftMax

/-!
# The soft maximum as a reference, characterised by a choice in two steps (trial)

Axioms of `Trial/Rules/RefAxioms.lean`, for a type with at least three actions.

* **`refTwoSteps_iff`**: a reference meets (R1), one number, (R2), names do not matter, (R3), a
  common shift, (R4), it reads levels only, (R5), monotone, and (R6), a group counts as one action,
  if and only if it is `(1/β) log Σ_a e^(β ℓ a)` for some `β ≠ 0`, or the level after the best
  action, or the level after the worst action. The last two are the limits `β → ±∞`.
* **`softMax_iff`**: with (R8′), a further action always raises it, in addition: if and only if it
  is this soft maximum with a number `β > 0`, that is, the version `softMaxRef` with this sharpness;
  and the number is determined. By `softMax_two` it is `log 2` divided by what a second action with
  the same level adds to the reference. In bits it is `(1/β) log₂ Σ_a 2^(β ℓ a)` (`softMax_bits`).
* `refTwoSteps_more_iff`: with (R8), a further action never lowers it, in the place of (R8′): the
  soft maximum with `β > 0`, or the level after the best action.
* `refTwoSteps_copies_iff`: with (R9), an action that is there twice changes nothing: the level
  after the best action or after the worst one. So (R9) excludes every soft maximum.

Neither continuity nor strict monotonicity is asked. That the reference of a single action is the
level after it is not asked either; it follows (`JoinData.single`).

**Status**: proved with the standard axioms only; no `sorry`; no new definition.
-/

namespace SafeAgents.Constrained

variable {A : Type}

/-! ### Values of the soft maximum -/

/-- The soft maximum of two actions with the same level is this level plus `(log 2)/β`.

* `A`: the actions
* `β`: the sharpness (implicit)
* `hβ`: `β ≠ 0`
* `a`, `b`: the two actions
* `x`: their level

The result is that equation. -/
theorem softMax_two {β : ℝ} (hβ : β ≠ 0) (a b : A) (x : ℝ) :
    softMax β [a, b] (fun _ => x) = x + Real.log 2 / β := by
  refine (eq_softMax hβ ?_).symm
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [mul_add, mul_div_cancel₀ _ hβ, Real.exp_add, Real.exp_log two_pos]
  ring

/-- **The soft maximum in bits**: with the sharpness `β log 2` it is `(1/β) log₂ Σ_a 2^(β ℓ a)`.

* `A`: the actions
* `β`: the sharpness in bits
* `l`: the menu
* `ℓ`: the levels

The result is that equation. -/
theorem softMax_bits (β : ℝ) (l : List A) (ℓ : A → ℝ) :
    softMax (β * Real.log 2) l ℓ =
      1 / β * Real.logb 2 (l.map fun a => (2 : ℝ) ^ (β * ℓ a)).sum := by
  have e : ∀ a, Real.exp (β * Real.log 2 * ℓ a) = (2 : ℝ) ^ (β * ℓ a) := fun a => by
    rw [Real.rpow_def_of_pos two_pos]
    ring_nf
  unfold softMax
  simp only [e, Real.logb]
  ring

/-- **A further action raises the soft maximum with `β > 0`.**

* `A`: the actions
* `β`: the sharpness (implicit)
* `hβ`: `0 < β`
* `l`: the menu (implicit)
* `hl`: it is not empty
* `z`: the further action
* `ℓ`: the levels

The result is the strict inequality. -/
theorem softMax_lt_cons {β : ℝ} (hβ : 0 < β) {l : List A} (hl : l ≠ []) (z : A) (ℓ : A → ℝ) :
    softMax β l ℓ < softMax β (z :: l) ℓ := by
  unfold softMax
  refine mul_lt_mul_of_pos_left (Real.log_lt_log (sum_exp_pos hl _) ?_) (one_div_pos.2 hβ)
  rw [List.map_cons, List.sum_cons]
  exact lt_add_of_pos_left _ (Real.exp_pos _)

/-! ### The reference that an operation builds up -/

/-- If the operation is a soft join, the reference is the soft maximum.

* `A`: the actions
* `Φ`, `op`: the function of the reference, and the operation (implicit)
* `h`: `op` builds up `Φ`
* `β`: the sharpness (implicit)
* `hβ`: `β ≠ 0`
* `he`: the operation is the soft join with the sharpness `β`
* `l`: the menu (implicit)
* `hl`, `hn`: it is not empty, and no action is listed twice
* `ℓ`: the levels

The result is `Φ l ℓ = softMax β l ℓ`. -/
theorem JoinData.eq_softMax {Φ : List A → (A → ℝ) → ℝ} {op : ℝ → ℝ → ℝ} (h : JoinData Φ op) {β : ℝ}
    (hβ : β ≠ 0) (he : ∀ x y, op x y = softJoin β x y) {l : List A} (hl : l ≠ []) (hn : l.Nodup)
    (ℓ : A → ℝ) : Φ l ℓ = softMax β l ℓ := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a l ih =>
    refine Constrained.eq_softMax hβ ?_
    rw [List.map_cons, List.sum_cons]
    by_cases h0 : l = []
    · subst h0
      rw [h.single, List.map_nil, List.sum_nil, add_zero]
    · rw [h.cons a l ℓ h0 hn, ih h0 (List.nodup_cons.1 hn).2, he, softJoin, ← mul_assoc,
        mul_one_div_cancel hβ, one_mul, Real.exp_log (by positivity), exp_softMax hβ h0, add_comm]

/-- If the operation is the maximum, the reference is the level after the best action.

* `A`, `Φ`, `op`, `h`: as in `JoinData.eq_softMax`
* `he`: the operation is the maximum
* `l`, `hl`, `hn`, `ℓ`: as in `JoinData.eq_softMax`

The result: some action of the menu has the level `Φ l ℓ`, and none a higher one. -/
theorem JoinData.best {Φ : List A → (A → ℝ) → ℝ} {op : ℝ → ℝ → ℝ} (h : JoinData Φ op)
    (he : ∀ x y, op x y = max x y) {l : List A} (hl : l ≠ []) (hn : l.Nodup) (ℓ : A → ℝ) :
    (∃ a ∈ l, ℓ a = Φ l ℓ) ∧ ∀ a ∈ l, ℓ a ≤ Φ l ℓ := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a l ih =>
    by_cases h0 : l = []
    · subst h0
      rw [h.single]
      exact ⟨⟨a, List.mem_cons_self, rfl⟩, fun b hb => by rw [List.mem_singleton.1 hb]⟩
    · obtain ⟨⟨b, hb, h1⟩, h2⟩ := ih h0 (List.nodup_cons.1 hn).2
      rw [h.cons a l ℓ h0 hn, he]
      refine ⟨?_, fun d hd => ?_⟩
      · rcases le_total (Φ l ℓ) (ℓ a) with hle | hle
        · exact ⟨a, List.mem_cons_self, (max_eq_right hle).symm⟩
        · exact ⟨b, List.mem_cons_of_mem _ hb, h1.trans (max_eq_left hle).symm⟩
      · rcases List.mem_cons.1 hd with rfl | hd
        · exact le_max_right _ _
        · exact (h2 d hd).trans (le_max_left _ _)

/-- If the operation is the minimum, the reference is the level after the worst action.

* `A`, `Φ`, `op`, `h`: as in `JoinData.eq_softMax`
* `he`: the operation is the minimum
* `l`, `hl`, `hn`, `ℓ`: as in `JoinData.eq_softMax`

The result: some action of the menu has the level `Φ l ℓ`, and none a lower one. -/
theorem JoinData.worst {Φ : List A → (A → ℝ) → ℝ} {op : ℝ → ℝ → ℝ} (h : JoinData Φ op)
    (he : ∀ x y, op x y = min x y) {l : List A} (hl : l ≠ []) (hn : l.Nodup) (ℓ : A → ℝ) :
    (∃ a ∈ l, ℓ a = Φ l ℓ) ∧ ∀ a ∈ l, Φ l ℓ ≤ ℓ a := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a l ih =>
    by_cases h0 : l = []
    · subst h0
      rw [h.single]
      exact ⟨⟨a, List.mem_cons_self, rfl⟩, fun b hb => by rw [List.mem_singleton.1 hb]⟩
    · obtain ⟨⟨b, hb, h1⟩, h2⟩ := ih h0 (List.nodup_cons.1 hn).2
      rw [h.cons a l ℓ h0 hn, he]
      refine ⟨?_, fun d hd => ?_⟩
      · rcases le_total (ℓ a) (Φ l ℓ) with hle | hle
        · exact ⟨a, List.mem_cons_self, (min_eq_right hle).symm⟩
        · exact ⟨b, List.mem_cons_of_mem _ hb, h1.trans (min_eq_left hle).symm⟩
      · rcases List.mem_cons.1 hd with rfl | hd
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans (h2 d hd)

/-! ### The characterisations -/

/-- **A group that counts as one action**: at least three actions. A reference meets (R1), (R2),
(R3), (R4), (R5) and (R6) if and only if it is a soft maximum of the levels with one number `β ≠ 0`
(a soft minimum for `β < 0`), or the level after the best action, or the level after the worst one.

* `A`: the actions
* `hA`: there are three different actions
* `R`: the reference

The result is the equivalence. -/
theorem refTwoSteps_iff (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) (R : Ref A) :
    (RefOne R ∧ RefLevels R ∧ RefNames R ∧ RefShift R ∧ RefMono R ∧ RefTwoSteps R) ↔
      (∃ β : ℝ, β ≠ 0 ∧ SameRef R (softMaxAt β)) ∨ SameRef R bestRef ∨ SameRef R worstRef := by
  constructor
  · rintro ⟨h1, h4, h2, h3, h5, h6⟩
    obtain ⟨a, b, z, hab, haz, hbz⟩ := hA
    obtain ⟨Φ, h⟩ := exists_levelMap h1 h4
    obtain ⟨op, hj⟩ := h.exists_joinData h2 h3 h5 h6 hab haz hbz
    rcases hj.join.classify with ⟨β, hβ, he⟩ | he | he
    · refine Or.inl ⟨β, hβ, fun c hc r => ?_⟩
      rw [h.eq c hc r, hj.eq_softMax hβ he hc.ne_nil hc.nodup]
      exact Iff.rfl
    · refine Or.inr (Or.inl fun c hc r => ?_)
      obtain ⟨⟨a, ha, h1⟩, h2⟩ := hj.best he hc.ne_nil hc.nodup c.after
      rw [h.eq c hc r]
      constructor
      · rintro rfl
        exact ⟨⟨a, ha, h1⟩, h2⟩
      · rintro ⟨⟨b, hb, h3⟩, h4⟩
        exact le_antisymm (h3 ▸ h2 b hb) (h1 ▸ h4 a ha)
    · refine Or.inr (Or.inr fun c hc r => ?_)
      obtain ⟨⟨a, ha, h1⟩, h2⟩ := hj.worst he hc.ne_nil hc.nodup c.after
      rw [h.eq c hc r]
      constructor
      · rintro rfl
        exact ⟨⟨a, ha, h1⟩, h2⟩
      · rintro ⟨⟨b, hb, h3⟩, h4⟩
        exact le_antisymm (h1 ▸ h4 a ha) (h3 ▸ h2 b hb)
  · have key : ∀ R' : Ref A, SameRef R R' → (RefOne R' ∧ RefLevels R' ∧ RefNames R' ∧ RefShift R' ∧
        RefMono R' ∧ RefTwoSteps R') → RefOne R ∧ RefLevels R ∧ RefNames R ∧ RefShift R ∧
          RefMono R ∧ RefTwoSteps R := fun R' h ⟨h1, h4, h2, h3, h5, h6⟩ =>
      ⟨h.symm.refOne h1, h.symm.refLevels h4, h.symm.refNames h2, h.symm.refShift h3,
        h.symm.refMono h5, h.symm.refTwoSteps h6⟩
    rintro (⟨β, hβ, h⟩ | h | h)
    · exact key _ h (softMaxAt_axioms hβ)
    · exact key _ h bestRef_axioms
    · exact key _ h worstRef_axioms

/-- Two soft maxima that are the same reference have the same sharpness.

* `A`: the actions
* `a`, `b`: two actions (implicit)
* `hab`: they differ
* `β`, `β'`: the two numbers (implicit)
* `hβ`, `hβ'`: neither is 0
* `h`: the references are the same

The result is `β = β'`. -/
theorem softMaxAt_inj {a b : A} (hab : a ≠ b) {β β' : ℝ} (hβ : β ≠ 0) (hβ' : β' ≠ 0)
    (h : SameRef (softMaxAt (A := A) β) (softMaxAt β')) : β = β' := by
  have hc := plainPoint_ok (l := [a, b]) (List.cons_ne_nil _ _) (by simp [hab]) fun _ => (0 : ℝ)
  have e : softMax β [a, b] (fun _ => (0 : ℝ)) = softMax β' [a, b] fun _ => 0 :=
    (h _ hc _).1 rfl
  rw [softMax_two hβ, softMax_two hβ', zero_add, zero_add,
    div_eq_div_iff hβ hβ'] at e
  exact (mul_left_cancel₀ (Real.log_pos one_lt_two).ne' e).symm

/-- **The soft maximum, characterised**: at least three actions. A reference meets (R1) to (R6) and
(R8′), a further action always raises it, if and only if it is `(1/β) log Σ_a e^(β ℓ a)` with a
number `β > 0`; and there is only one such number.

* `A`: the actions
* `hA`: there are three different actions
* `R`: the reference

The result is the equivalence. -/
theorem softMax_iff (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) (R : Ref A) :
    (RefOne R ∧ RefLevels R ∧ RefNames R ∧ RefShift R ∧ RefMono R ∧ RefTwoSteps R ∧
      RefMoreStrict R) ↔ ∃! β : ℝ, 0 < β ∧ SameRef R (softMaxAt β) := by
  have hA' := hA
  obtain ⟨a, b, z, hab, -, -⟩ := hA'
  have hc := plainPoint_ok (l := [a]) (List.cons_ne_nil _ _) (by simp) fun _ => (0 : ℝ)
  have hc' := plainPoint_ok (l := [b, a]) (List.cons_ne_nil _ _) (by simp [hab.symm])
    fun _ => (0 : ℝ)
  have hz : b ∉ (plainPoint [a] fun _ => (0 : ℝ)).menu := by simp [plainPoint, hab.symm]
  constructor
  · rintro ⟨h1, h4, h2, h3, h5, h6, h8⟩
    have key : ∀ r r', R (plainPoint [a] fun _ => 0) r → R (plainPoint [b, a] fun _ => 0) r' →
        r < r' := h8 _ hc b hz hc'
    rcases (refTwoSteps_iff hA R).1 ⟨h1, h4, h2, h3, h5, h6⟩ with ⟨β, hβ, h⟩ | h | h
    · have e1 : softMax β [a] (fun _ => (0 : ℝ)) = 0 := by
        refine (eq_softMax hβ ?_).symm
        simp
      have e := key 0 _ ((h _ hc 0).2 e1.symm) ((h _ hc' _).2 rfl)
      have e2 : softMax β (plainPoint [b, a] fun _ => (0 : ℝ)).menu
          (plainPoint [b, a] fun _ => (0 : ℝ)).after = 0 + Real.log 2 / β := softMax_two hβ b a 0
      rw [e2, zero_add] at e
      have hβ0 : 0 < β := (div_pos_iff_of_pos_left (Real.log_pos one_lt_two)).1 e
      exact ⟨β, ⟨hβ0, h⟩, fun β' h' =>
        softMaxAt_inj hab h'.1.ne' hβ fun c hc r => (h'.2 c hc r).symm.trans (h c hc r)⟩
    · refine absurd (key 0 0 ((h _ hc 0).2 ⟨⟨a, List.mem_cons_self, rfl⟩, fun _ _ => le_rfl⟩)
        ((h _ hc' 0).2 ⟨⟨a, by simp [plainPoint], rfl⟩, fun _ _ => le_rfl⟩)) (lt_irrefl _)
    · refine absurd (key 0 0 ((h _ hc 0).2 ⟨⟨a, List.mem_cons_self, rfl⟩, fun _ _ => le_rfl⟩)
        ((h _ hc' 0).2 ⟨⟨a, by simp [plainPoint], rfl⟩, fun _ _ => le_rfl⟩)) (lt_irrefl _)
  · rintro ⟨β, ⟨hβ, h⟩, -⟩
    obtain ⟨h1, h4, h2, h3, h5, h6⟩ := (refTwoSteps_iff hA R).2 (Or.inl ⟨β, hβ.ne', h⟩)
    refine ⟨h1, h4, h2, h3, h5, h6, h.symm.refMoreStrict fun c hc z _ _ r r' hr hr' => ?_⟩
    have e : r = softMax β c.menu c.after := hr
    have e' : r' = softMax β (z :: c.menu) c.after := hr'
    rw [e, e']
    exact softMax_lt_cons hβ hc.ne_nil z _

/-- **With "a further action never lowers it"** in the place of "always raises it": the soft maximum
with some `β > 0`, or the level after the best action.

* `A`: the actions
* `hA`: there are three different actions
* `R`: the reference

The result is the equivalence. -/
theorem refTwoSteps_more_iff (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) (R : Ref A) :
    (RefOne R ∧ RefLevels R ∧ RefNames R ∧ RefShift R ∧ RefMono R ∧ RefTwoSteps R ∧ RefMore R) ↔
      (∃ β : ℝ, 0 < β ∧ SameRef R (softMaxAt β)) ∨ SameRef R bestRef := by
  classical
  have hA' := hA
  obtain ⟨a, b, z, hab, -, -⟩ := hA'
  constructor
  · rintro ⟨h1, h4, h2, h3, h5, h6, h8⟩
    have hz : ∀ ℓ : A → ℝ, b ∉ (plainPoint [a] ℓ).menu := fun ℓ => by simp [plainPoint, hab.symm]
    have hc : ∀ ℓ : A → ℝ, (plainPoint [a] ℓ).Ok := plainPoint_ok (List.cons_ne_nil _ _) (by simp)
    have hc' : ∀ ℓ : A → ℝ, (plainPoint [b, a] ℓ).Ok :=
      plainPoint_ok (List.cons_ne_nil _ _) (by simp [hab.symm])
    have key : ∀ (ℓ : A → ℝ) r r', R (plainPoint [a] ℓ) r → R (plainPoint [b, a] ℓ) r' → r ≤ r' :=
      fun ℓ => h8 _ (hc ℓ) b (hz ℓ) (hc' ℓ)
    rcases (refTwoSteps_iff hA R).1 ⟨h1, h4, h2, h3, h5, h6⟩ with ⟨β, hβ, h⟩ | h | h
    · have e1 : softMax β [a] (fun _ => (0 : ℝ)) = 0 := by
        refine (eq_softMax hβ ?_).symm
        simp
      have e := key _ 0 _ ((h _ (hc _) 0).2 e1.symm) ((h _ (hc' _) _).2 rfl)
      have e2 : softMax β (plainPoint [b, a] fun _ => (0 : ℝ)).menu
          (plainPoint [b, a] fun _ => (0 : ℝ)).after = 0 + Real.log 2 / β := softMax_two hβ b a 0
      rw [e2, zero_add] at e
      refine Or.inl ⟨β, lt_of_le_of_ne ?_ hβ.symm, h⟩
      by_contra hneg
      exact absurd e (not_le.2 (div_neg_of_pos_of_neg (Real.log_pos one_lt_two) (not_le.1 hneg)))
    · exact Or.inr h
    · -- an action that is worse than the only one lowers the least level
      have e := key (fun x => if x = a then 0 else -1) 0 (-1)
        ((h _ (hc _) 0).2 ⟨⟨a, List.mem_cons_self, by simp [plainPoint]⟩, fun x hx => by
          rw [List.mem_singleton.1 hx]
          simp [plainPoint]⟩)
        ((h _ (hc' _) (-1)).2 ⟨⟨b, List.mem_cons_self, by simp [plainPoint, hab.symm]⟩,
          fun x _ => by
            show (-1 : ℝ) ≤ if x = a then 0 else -1
            split_ifs <;> norm_num⟩)
      exact absurd e (by norm_num)
  · rintro (⟨β, hβ, h⟩ | h)
    · obtain ⟨h1, h4, h2, h3, h5, h6⟩ := (refTwoSteps_iff hA R).2 (Or.inl ⟨β, hβ.ne', h⟩)
      refine ⟨h1, h4, h2, h3, h5, h6, h.symm.refMore fun c hc z _ _ r r' hr hr' => ?_⟩
      have e : r = softMax β c.menu c.after := hr
      have e' : r' = softMax β (z :: c.menu) c.after := hr'
      rw [e, e']
      exact (softMax_lt_cons hβ hc.ne_nil z _).le
    · obtain ⟨h1, h4, h2, h3, h5, h6⟩ := (refTwoSteps_iff hA R).2 (Or.inr (Or.inl h))
      refine ⟨h1, h4, h2, h3, h5, h6, h.symm.refMore ?_⟩
      rintro c hc z _ _ r r' ⟨⟨d, hd, e⟩, -⟩ ⟨-, h'⟩
      rw [← e]
      exact h' d (List.mem_cons_of_mem _ hd)

/-- **With "an action that is there twice changes nothing"**: the level after the best action, or
the level after the worst one. No soft maximum meets it.

* `A`: the actions
* `hA`: there are three different actions
* `R`: the reference

The result is the equivalence. -/
theorem refTwoSteps_copies_iff (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) (R : Ref A) :
    (RefOne R ∧ RefLevels R ∧ RefNames R ∧ RefShift R ∧ RefMono R ∧ RefTwoSteps R ∧ RefCopies R) ↔
      SameRef R bestRef ∨ SameRef R worstRef := by
  have hA' := hA
  obtain ⟨a, b, z, hab, -, -⟩ := hA'
  constructor
  · rintro ⟨h1, h4, h2, h3, h5, h6, h9⟩
    rcases (refTwoSteps_iff hA R).1 ⟨h1, h4, h2, h3, h5, h6⟩ with ⟨β, hβ, h⟩ | h
    · have hc := plainPoint_ok (l := [a]) (List.cons_ne_nil _ _) (by simp) fun _ => (0 : ℝ)
      have hc' := plainPoint_ok (l := [b, a]) (List.cons_ne_nil _ _) (by simp [hab.symm])
        fun _ => (0 : ℝ)
      have e1 : softMax β [a] (fun _ => (0 : ℝ)) = 0 := by
        refine (eq_softMax hβ ?_).symm
        simp
      have e := h9 _ hc a List.mem_cons_self b (by simp [plainPoint, hab.symm]) hc' rfl rfl
        (fun _ _ _ _ => rfl) 0 _ ((h _ hc 0).2 e1.symm) ((h _ hc' _).2 rfl)
      have e2 : softMax β (plainPoint [b, a] fun _ => (0 : ℝ)).menu
          (plainPoint [b, a] fun _ => (0 : ℝ)).after = 0 + Real.log 2 / β := softMax_two hβ b a 0
      rw [e2, zero_add] at e
      exact absurd e (div_ne_zero (Real.log_pos one_lt_two).ne' hβ)
    · exact h
  · rintro (h | h)
    · obtain ⟨h1, h4, h2, h3, h5, h6⟩ := (refTwoSteps_iff hA R).2 (Or.inr (Or.inl h))
      refine ⟨h1, h4, h2, h3, h5, h6, h.symm.refCopies ?_⟩
      rintro c hc a ha z _ _ e _ _ r r' ⟨⟨d, hd, h1⟩, h2⟩ ⟨⟨d', hd', h1'⟩, h2'⟩
      refine le_antisymm ?_ (h1 ▸ h2' d (List.mem_cons_of_mem _ hd))
      rw [← h1']
      rcases List.mem_cons.1 hd' with rfl | hd'
      · exact (le_of_eq e).trans (h2 a ha)
      · exact h2 d' hd'
    · obtain ⟨h1, h4, h2, h3, h5, h6⟩ := (refTwoSteps_iff hA R).2 (Or.inr (Or.inr h))
      refine ⟨h1, h4, h2, h3, h5, h6, h.symm.refCopies ?_⟩
      rintro c hc a ha z _ _ e _ _ r r' ⟨⟨d, hd, h1⟩, h2⟩ ⟨⟨d', hd', h1'⟩, h2'⟩
      refine le_antisymm (h1 ▸ h2' d (List.mem_cons_of_mem _ hd)) ?_
      rw [← h1']
      rcases List.mem_cons.1 hd' with rfl | hd'
      · exact (h2 a ha).trans (le_of_eq e.symm)
      · exact h2 d' hd'

end SafeAgents.Constrained

import Trial.Rules.RefAxiomsJoin
import Trial.Rules.RefAxiomsMap

/-!
# The soft maximum, the best and the worst action meet the two-step axioms (trial)

First part of the characterisation of the soft maximum as a reference
(`Trial/Rules/RefAxiomsTwoSteps.lean`), with the axioms of `Trial/Rules/RefAxioms.lean`.

* `softMaxAt_axioms`, `bestRef_axioms`, `worstRef_axioms`: the soft maximum
  `(1/β) log Σ_a e^(β ℓ a)` for every `β ≠ 0`, the level after the best action and the level after
  the worst one meet (R1) to (R6): one number, names, a common shift, levels only, monotone, a
  group counts as one action.
* `LevelMap.exists_joinData`: conversely, for at least three actions the axioms give one operation
  on two levels (`JoinOn` of `Trial/Rules/RefAxiomsJoin.lean`) that builds up the reference of a
  menu action by action. That a single action has its own level as the reference follows.

**Status**: proved with the standard axioms only; no `sorry`. New definition: `JoinData`, a device
of the proof.
-/

namespace SafeAgents.Constrained

variable {A : Type}

/-! ### The soft maximum meets the axioms -/

/-- The exponential of the soft maximum is the sum of the exponentials.

* `A`: the actions
* `β`: the sharpness (implicit)
* `hβ`: `β ≠ 0`
* `l`: the menu (implicit)
* `hl`: it is not empty
* `ℓ`: the levels

The result is that equation. -/
theorem exp_softMax {β : ℝ} (hβ : β ≠ 0) {l : List A} (hl : l ≠ []) (ℓ : A → ℝ) :
    Real.exp (β * softMax β l ℓ) = (l.map fun b => Real.exp (β * ℓ b)).sum := by
  rw [softMax, ← mul_assoc, mul_one_div_cancel hβ, one_mul, Real.exp_log (sum_exp_pos hl _)]

/-- A number is the soft maximum if its exponential is the sum of the exponentials.

* `A`: the actions
* `β`: the sharpness (implicit)
* `hβ`: `β ≠ 0`
* `l`: the menu (implicit)
* `ℓ`: the levels (implicit)
* `r`: the number (implicit)
* `h`: the equation

The result is `r = softMax β l ℓ`. -/
theorem eq_softMax {β : ℝ} (hβ : β ≠ 0) {l : List A} {ℓ : A → ℝ} {r : ℝ}
    (h : Real.exp (β * r) = (l.map fun b => Real.exp (β * ℓ b)).sum) : r = softMax β l ℓ := by
  rw [softMax, ← h, Real.log_exp, ← mul_assoc, one_div_mul_cancel hβ, one_mul]

/-- The soft maximum reads the levels on the menu only.

* `A`: the actions
* `β`: the sharpness
* `l`: the menu (implicit)
* `ℓ`, `ℓ'`: the levels (implicit)
* `h`: they agree on the menu

The result is the equality. -/
theorem softMax_congr (β : ℝ) {l : List A} {ℓ ℓ' : A → ℝ} (h : ∀ a ∈ l, ℓ a = ℓ' a) :
    softMax β l ℓ = softMax β l ℓ' := by
  unfold softMax
  rw [List.map_congr_left fun a ha => by rw [h a ha]]

/-- **The soft maximum is monotone in the levels**, for `β` of either sign.

* `A`: the actions
* `β`: the sharpness (implicit)
* `hβ`: `β ≠ 0`
* `l`: the menu (implicit)
* `hl`: it is not empty
* `ℓ`, `ℓ'`: the levels (implicit)
* `h`: no level on the menu falls

The result is the inequality. -/
theorem softMax_mono {β : ℝ} (hβ : β ≠ 0) {l : List A} (hl : l ≠ []) {ℓ ℓ' : A → ℝ}
    (h : ∀ a ∈ l, ℓ a ≤ ℓ' a) : softMax β l ℓ ≤ softMax β l ℓ' := by
  unfold softMax
  rcases lt_or_gt_of_ne hβ with h0 | h0
  · refine mul_le_mul_of_nonpos_left (Real.log_le_log (sum_exp_pos hl _) ?_)
      (one_div_neg.2 h0).le
    exact List.sum_le_sum fun a ha =>
      Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left (h a ha) h0.le)
  · refine mul_le_mul_of_nonneg_left (Real.log_le_log (sum_exp_pos hl _) ?_)
      (one_div_pos.2 h0).le
    exact List.sum_le_sum fun a ha =>
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (h a ha) h0.le)

/-- **The soft maximum meets the axioms (R1) to (R6)**, for every `β ≠ 0`.

* `A`: the actions
* `β`: the sharpness (implicit)
* `hβ`: `β ≠ 0`

The result is the conjunction. -/
theorem softMaxAt_axioms {β : ℝ} (hβ : β ≠ 0) :
    RefOne (softMaxAt (A := A) β) ∧ RefLevels (softMaxAt (A := A) β) ∧
      RefNames (softMaxAt (A := A) β) ∧ RefShift (softMaxAt (A := A) β) ∧
      RefMono (softMaxAt (A := A) β) ∧ RefTwoSteps (softMaxAt (A := A) β) := by
  refine ⟨fun c _ => ⟨_, rfl, fun _ h => h⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro c c' _ _ hm ha r hr
    have h : r = softMax β c.menu c.after := hr
    show r = softMax β c'.menu c'.after
    rw [h, hm]
    exact softMax_congr β fun a h' => (ha a h').symm
  · intro c _ σ l hl r hr
    have h : r = softMax β c.menu c.after := hr
    show r = softMax β l fun a => c.after (σ.symm a)
    rw [h, softMax_rename β c.after σ hl]
  · intro c hc δ r hr
    have h : r = softMax β c.menu c.after := hr
    show r + δ = softMax β c.menu fun a => c.after a + δ
    rw [h, softMax_add hβ hc.ne_nil]
  · intro c hc ℓ hle r r' hr hr'
    have h : r = softMax β c.menu c.after := hr
    have h' : r' = softMax β c.menu ℓ := hr'
    rw [h, h']
    exact softMax_mono hβ hc.ne_nil hle
  · intro c l m z ℓ hl hlm hz h0 hm r r' hr hr'
    have h0 : ℓ z = softMax β l c.after := h0
    have h : r = softMax β (l ++ m) c.after := hr
    have h' : r' = softMax β (z :: m) ℓ := hr'
    rw [h]
    refine eq_softMax hβ ?_
    rw [h', exp_softMax hβ (List.cons_ne_nil _ _), List.map_cons, List.sum_cons, h0,
      exp_softMax hβ hl.ne_nil, List.map_append, List.sum_append]
    exact congrArg (_ + ·) (congrArg List.sum (List.map_congr_left fun b hb => by rw [hm b hb]))

/-! ### The best and the worst action meet the axioms -/

/-- **The level after the best action meets the axioms (R1) to (R6).**

* `A`: the actions

The result is the conjunction. -/
theorem bestRef_axioms : RefOne (bestRef (A := A)) ∧ RefLevels (bestRef (A := A)) ∧
    RefNames (bestRef (A := A)) ∧ RefShift (bestRef (A := A)) ∧ RefMono (bestRef (A := A)) ∧
    RefTwoSteps (bestRef (A := A)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨a, ha, h⟩ := Set.exists_max_image {a | a ∈ c.menu} c.after (List.finite_toSet _)
      (List.exists_mem_of_ne_nil _ hc.ne_nil)
    refine ⟨c.after a, ⟨⟨a, ha, rfl⟩, h⟩, ?_⟩
    rintro r ⟨⟨b, hb, rfl⟩, h'⟩
    exact le_antisymm (h b hb) (h' a ha)
  · rintro c c' _ _ hm ha r ⟨⟨a, h, h1⟩, h2⟩
    exact ⟨⟨a, hm ▸ h, (ha a h).trans h1⟩, fun b hb => by
      rw [hm] at hb
      rw [ha b hb]
      exact h2 b hb⟩
  · rintro c _ σ l hl r ⟨⟨a, h, h1⟩, h2⟩
    refine ⟨⟨σ a, hl.mem_iff.2 (List.mem_map_of_mem h), ?_⟩, fun b hb => ?_⟩
    · show c.after (σ.symm (σ a)) = r
      rw [σ.symm_apply_apply, h1]
    · obtain ⟨b', hb', rfl⟩ := List.mem_map.1 (hl.mem_iff.1 hb)
      show c.after (σ.symm (σ b')) ≤ r
      rw [σ.symm_apply_apply]
      exact h2 b' hb'
  · rintro c _ δ r ⟨⟨a, h, h1⟩, h2⟩
    exact ⟨⟨a, h, congrArg (· + δ) h1⟩, fun b hb => add_le_add_left (h2 b hb) δ⟩
  · rintro c _ ℓ hle r r' ⟨⟨a, h, h1⟩, -⟩ ⟨-, h2⟩
    rw [← h1]
    exact (hle a h).trans (h2 a h)
  · rintro c l m z ℓ hl hlm hz ⟨⟨a, ha, h1⟩, h2⟩ hm r r' ⟨⟨b, hb, h3⟩, h4⟩ ⟨⟨d, hd, h5⟩, h6⟩
    have hz' : ℓ z ≤ r' := h6 z List.mem_cons_self
    refine le_antisymm ?_ ?_
    · rw [← h5]
      rcases List.mem_cons.1 hd with rfl | hd
      · show ℓ d ≤ r
        rw [← h1]
        exact h4 a (List.mem_append_left _ ha)
      · show ℓ d ≤ r
        rw [hm d hd]
        exact h4 d (List.mem_append_right _ hd)
    · rw [← h3]
      rcases List.mem_append.1 hb with hb | hb
      · exact (h2 b hb).trans hz'
      · show c.after b ≤ r'
        rw [← hm b hb]
        exact h6 b (List.mem_cons_of_mem _ hb)

/-- **The level after the worst action meets the axioms (R1) to (R6).**

* `A`: the actions

The result is the conjunction. -/
theorem worstRef_axioms : RefOne (worstRef (A := A)) ∧ RefLevels (worstRef (A := A)) ∧
    RefNames (worstRef (A := A)) ∧ RefShift (worstRef (A := A)) ∧ RefMono (worstRef (A := A)) ∧
    RefTwoSteps (worstRef (A := A)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨a, ha, h⟩ := Set.exists_min_image {a | a ∈ c.menu} c.after (List.finite_toSet _)
      (List.exists_mem_of_ne_nil _ hc.ne_nil)
    refine ⟨c.after a, ⟨⟨a, ha, rfl⟩, h⟩, ?_⟩
    rintro r ⟨⟨b, hb, rfl⟩, h'⟩
    exact le_antisymm (h' a ha) (h b hb)
  · rintro c c' _ _ hm ha r ⟨⟨a, h, h1⟩, h2⟩
    exact ⟨⟨a, hm ▸ h, (ha a h).trans h1⟩, fun b hb => by
      rw [hm] at hb
      rw [ha b hb]
      exact h2 b hb⟩
  · rintro c _ σ l hl r ⟨⟨a, h, h1⟩, h2⟩
    refine ⟨⟨σ a, hl.mem_iff.2 (List.mem_map_of_mem h), ?_⟩, fun b hb => ?_⟩
    · show c.after (σ.symm (σ a)) = r
      rw [σ.symm_apply_apply, h1]
    · obtain ⟨b', hb', rfl⟩ := List.mem_map.1 (hl.mem_iff.1 hb)
      show r ≤ c.after (σ.symm (σ b'))
      rw [σ.symm_apply_apply]
      exact h2 b' hb'
  · rintro c _ δ r ⟨⟨a, h, h1⟩, h2⟩
    exact ⟨⟨a, h, congrArg (· + δ) h1⟩, fun b hb => add_le_add_left (h2 b hb) δ⟩
  · rintro c _ ℓ hle r r' ⟨-, h2⟩ ⟨⟨a, h, h1⟩, -⟩
    rw [← h1]
    exact (h2 a h).trans (hle a h)
  · rintro c l m z ℓ hl hlm hz ⟨⟨a, ha, h1⟩, h2⟩ hm r r' ⟨⟨b, hb, h3⟩, h4⟩ ⟨⟨d, hd, h5⟩, h6⟩
    have hz' : r' ≤ ℓ z := h6 z List.mem_cons_self
    refine le_antisymm ?_ ?_
    · rw [← h3]
      rcases List.mem_append.1 hb with hb | hb
      · exact hz'.trans (h2 b hb)
      · show r' ≤ c.after b
        rw [← hm b hb]
        exact h6 b (List.mem_cons_of_mem _ hb)
    · rw [← h5]
      rcases List.mem_cons.1 hd with rfl | hd
      · show r ≤ ℓ d
        rw [← h1]
        exact h4 a (List.mem_append_left _ ha)
      · show r ≤ ℓ d
        rw [hm d hd]
        exact h4 d (List.mem_append_right _ hd)

/-! ### From the axioms to one operation on two levels -/

/-- **What the axioms (R1) to (R6) give**: one operation `op` that joins two levels, such that the
reference of a menu is built up action by action.

* `A`: the actions
* `Φ`: the function of the menu and the levels
* `op`: the operation

The result is a proposition. -/
structure JoinData (Φ : List A → (A → ℝ) → ℝ) (op : ℝ → ℝ → ℝ) : Prop where
  /-- the operation is a join of two levels

  * `A`, `Φ`, `op`, `self`: as in `JoinData`, and the proof of it -/
  join : JoinOn op
  /-- the reference of a single action is the level after it

  * `A`, `Φ`, `op`, `self`: as in `join` -/
  single : ∀ (a : A) (ℓ : A → ℝ), Φ [a] ℓ = ℓ a
  /-- a further action joins with its level

  * `A`, `Φ`, `op`, `self`: as in `join` -/
  cons : ∀ (a : A) (l : List A) (ℓ : A → ℝ), l ≠ [] → (a :: l).Nodup →
    Φ (a :: l) ℓ = op (Φ l ℓ) (ℓ a)

/-- **The axioms (R2), (R3), (R5) and (R6) give such an operation**, for at least three actions.

* `A`: the actions
* `R`, `Φ`: the reference, and its function (implicit)
* `h`: `Φ` is the function of `R`
* `h2`, `h3`, `h5`, `h6`: (R2), (R3), (R5) and (R6)
* `a`, `b`, `z`: three actions (implicit)
* `hab`, `haz`, `hbz`: they are different

The result is the operation. -/
theorem LevelMap.exists_joinData {R : Ref A} {Φ : List A → (A → ℝ) → ℝ} (h : LevelMap R Φ)
    (h2 : RefNames R) (h3 : RefShift R) (h5 : RefMono R) (h6 : RefTwoSteps R) {a b z : A}
    (hab : a ≠ b) (haz : a ≠ z) (hbz : b ≠ z) : ∃ op, JoinData Φ op := by
  classical
  -- two levels on `a` and `b`
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ → A → ℝ, ∀ x y t, f x y t = if t = a then x else y :=
    ⟨fun x y t => if t = a then x else y, fun _ _ _ => rfl⟩
  have fa : ∀ x y, f x y a = x := fun x y => by rw [hf, ite_eq_left rfl]
  have fb : ∀ x y, f x y b = y := fun x y => by rw [hf, ite_eq_right hab.symm]
  have hl2 : ∀ {c d : A}, c ≠ d → [c, d] ≠ [] ∧ [c, d].Nodup := fun {c d} hcd =>
    ⟨List.cons_ne_nil _ _, by simp [hcd]⟩
  have hl1 : ∀ c : A, [c] ≠ [] ∧ [c].Nodup := fun c => ⟨List.cons_ne_nil _ _, by simp⟩
  obtain ⟨op, hop⟩ : ∃ op : ℝ → ℝ → ℝ, ∀ x y, op x y = Φ [a, b] (f x y) := ⟨_, fun _ _ => rfl⟩
  have hpair : ∀ c d : A, c ≠ d → ∀ ℓ : A → ℝ, Φ [c, d] ℓ = op (ℓ c) (ℓ d) := fun c d hcd ℓ => by
    rw [hop]
    exact h.pair h2 hab hcd (fa _ _) (fb _ _)
  -- a group in the place of one action
  have htwo : ∀ (l : List A) (c d : A), l ≠ [] → (l ++ [d]).Nodup → c ≠ d → ∀ ℓ : A → ℝ,
      Φ (l ++ [d]) ℓ = op (Φ l ℓ) (ℓ d) := fun l c d hl hn hcd ℓ => by
    have e := h.twoSteps h6 (z := c) hl hn (by simpa using hcd) (ℓ := ℓ)
      (ℓ' := Function.update ℓ c (Φ l ℓ)) (Function.update_self _ _ _) fun x hx => by
        rw [List.mem_singleton.1 hx]
        exact Function.update_of_ne hcd.symm _ _
    rw [← e, hpair c d hcd, Function.update_self, Function.update_of_ne hcd.symm]
  have hcomm : ∀ x y, op x y = op y x := fun x y => by
    rw [hop, ← h.perm h2 (hl2 hab).1 (hl2 hab).2 (List.Perm.swap a b []) (f x y),
      hpair b a hab.symm, fa, fb]
  have hshift : ∀ x y t, op (x + t) (y + t) = op x y + t := fun x y t => by
    rw [hop, hop, ← h.shift h3 (hl2 hab).1 (hl2 hab).2]
    refine h.reads _ (hl2 hab).1 (hl2 hab).2 _ _ fun u _ => ?_
    rw [hf, hf]
    split_ifs <;> rfl
  have hj : JoinOn op := by
    refine ⟨hcomm, fun x y w => ?_, fun x x' y hx => ?_, hshift⟩
    · obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : A → ℝ, ℓ a = x ∧ ℓ b = y ∧ ℓ z = w :=
        ⟨fun t => if t = a then x else if t = b then y else w, by simp, by simp [hab.symm],
          by simp [haz.symm, hbz.symm]⟩
      have n1 : ([a, b] ++ [z]).Nodup := by simp [hab, haz, hbz]
      have n2 : ([b, z] ++ [a]).Nodup := by simp [hab.symm, haz.symm, hbz]
      have e1 := htwo [a, b] a z (hl2 hab).1 n1 haz ℓ
      have e2 := htwo [b, z] b a (hl2 hbz).1 n2 hab.symm ℓ
      have e3 : Φ ([a, b] ++ [z]) ℓ = Φ ([b, z] ++ [a]) ℓ :=
        h.perm h2 (by simp) n2 (List.perm_append_comm (l₁ := [a]) (l₂ := [b, z])) ℓ
      rw [hpair a b hab, hℓ.1, hℓ.2.1, hℓ.2.2] at e1
      rw [hpair b z hbz, hℓ.1, hℓ.2.1, hℓ.2.2] at e2
      rw [← e1, e3, e2, hcomm]
    · rw [hop, hop]
      refine h.mono h5 (hl2 hab).1 (hl2 hab).2 fun u _ => ?_
      rw [hf, hf]
      split_ifs
      · exact hx
      · exact le_rfl
  -- the reference of one action
  have hone : ∀ (c : A) (ℓ : A → ℝ), Φ [c] ℓ = Φ [c] (fun _ => 0) + ℓ c := fun c ℓ => by
    rw [← h.shift h3 (hl1 c).1 (hl1 c).2]
    refine h.reads _ (hl1 c).1 (hl1 c).2 _ _ fun u hu => ?_
    rw [List.mem_singleton.1 hu, zero_add]
  have hzero : Φ [a] (fun _ => 0) = 0 := by
    have key : ∀ x y, op x y = op (Φ [a] (fun _ => 0) + x) y := fun x y => by
      have e := htwo [a] a b (hl1 a).1 (hl2 hab).2 hab (f x y)
      have e' : Φ ([a] ++ [b]) (f x y) = op x y := by
        rw [hop]
        rfl
      rw [e', hone, fa, fb] at e
      exact e
    have e1 := key 0 0
    have e2 := key 0 (Φ [a] fun _ => 0)
    have e3 := hshift 0 0 (Φ [a] fun _ => 0)
    rw [add_zero] at e1 e2
    rw [zero_add] at e3
    rw [e3, hcomm, ← e1] at e2
    linarith
  have hsingle : ∀ (c : A) (ℓ : A → ℝ), Φ [c] ℓ = ℓ c := fun c ℓ => by
    have e : Φ [c] (fun _ => 0) = Φ [a] fun _ => 0 :=
      h.names h2 (hl1 a).1 (hl1 a).2 (Equiv.swap a c) (by simp) fun _ => 0
    rw [hone, e, hzero, zero_add]
  refine ⟨op, hj, hsingle, fun c l ℓ hl hn => ?_⟩
  obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil l hl
  have hdc : d ≠ c := fun e => (List.nodup_cons.1 hn).1 (e ▸ hd)
  have hp : (l ++ [c]).Perm (c :: l) := List.perm_append_comm (l₁ := l) (l₂ := [c])
  rw [← htwo l d c hl (hp.nodup_iff.2 hn) hdc ℓ]
  exact (h.perm h2 (List.cons_ne_nil _ _) hn hp ℓ).symm

end SafeAgents.Constrained

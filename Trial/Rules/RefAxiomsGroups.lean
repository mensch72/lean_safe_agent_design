import Trial.Rules.RefAxiomsOneMenu

/-!
# The soft mean as a reference, characterised by groups that keep their size (trial)

Axioms of `Trial/Rules/RefAxioms.lean`, for a type with at least three actions.

* **`refGroups_iff`**: a reference meets (R1), one number, (R2), names do not matter, (R3), a common
  shift, (R4), it reads levels only, (R5′), strictly monotone, and (R7), a group counts as many
  times as it has actions, if and only if it is the soft mean `(1/β) log ((Σ_a e^(β ℓ a))/n)` for
  some real number `β`, the plain mean for `β = 0`; and there is only one such number.
* **`softMean_iff`**: with (R21), it lies above the plain mean where two levels differ, in addition:
  if and only if this number is positive, that is, the version `softMeanRef` with this sharpness.

So the two readings of a choice in two steps separate the soft maximum (R6) from the soft mean (R7)
(`Trial/Rules/RefAxiomsTwoSteps.lean`). Continuity is not asked; it follows from (R3) and (R5′).

**Status**: proved with the standard axioms only; no `sorry`. New definition, for review:
`RefAboveMean`.
-/

namespace SafeAgents.Constrained

variable {A : Type}

/-- **(R21) Above the plain mean**: where the levels after two available actions differ, the
reference is higher than the plain mean of the levels, which a robot that chooses blindly leaves
on average.

* `A`: the actions
* `R`: the reference

The result is that proposition. -/
def RefAboveMean (R : Ref A) : Prop :=
  ∀ c : ChoicePoint A, c.Ok → (∃ a ∈ c.menu, ∃ b ∈ c.menu, c.after a ≠ c.after b) →
    ∀ r, R c r → (c.menu.map c.after).sum / c.menu.length < r

/-! ### From one menu to all -/

/-- **From a menu to a part of it**: if the value on the menu `l ++ m` has the form with the number
`β`, so has the value on `l`, under (R7).

* `A`: the actions
* `R`, `Φ`: the reference, and its function (implicit)
* `h`: `Φ` is the function of `R`
* `h7`: (R7)
* `l`, `m`: the part, and the other actions (implicit)
* `hl`, `hn`: the part is not empty, and no action is listed twice
* `β`: the number (implicit)
* `hβ`: the form on the whole menu
* `ℓ`: the levels

The result is the form on the part. -/
theorem LevelMap.gen_part {R : Ref A} {Φ : List A → (A → ℝ) → ℝ} (h : LevelMap R Φ)
    (h7 : RefGroups R) {l m : List A} (hl : l ≠ []) (hn : (l ++ m).Nodup) {β : ℝ}
    (hβ : ∀ ℓ : A → ℝ, ((l ++ m).map fun a => expGen β (ℓ a)).sum =
      (l ++ m).length * expGen β (Φ (l ++ m) ℓ)) (ℓ : A → ℝ) :
    (l.map fun a => expGen β (ℓ a)).sum = l.length * expGen β (Φ l ℓ) := by
  classical
  have hd := List.disjoint_of_nodup_append hn
  obtain ⟨k, hk, hk'⟩ : ∃ k : A → ℝ, (∀ a ∈ l, k a = Φ l ℓ) ∧ ∀ b ∈ m, k b = ℓ b :=
    ⟨fun a => if a ∈ l then Φ l ℓ else ℓ a, fun a ha => ite_eq_left ha, fun b hb =>
      ite_eq_right fun hbl => hd hbl hb⟩
  have e := hβ k
  rw [h.groups h7 hl hn hk hk', ← hβ ℓ, List.map_append, List.sum_append, List.map_append,
    List.sum_append, List.map_congr_left fun a ha => congrArg (expGen β) (hk a ha),
    List.map_const', List.sum_replicate, nsmul_eq_mul,
    List.map_congr_left fun b hb => congrArg (expGen β) (hk' b hb)] at e
  linarith

/-- **The number is determined by the means of two levels.**

* `β`, `β'`: the two numbers (implicit)
* `hβ`: the first one is not 0
* `H`: whenever `r` is the mean of `x` and `y` for `β`, it is so for `β'`

The result is `β' = β`. -/
theorem expGen_two_inj {β β' : ℝ} (hβ : β ≠ 0)
    (H : ∀ x y r, expGen β x + expGen β y = 2 * expGen β r →
      expGen β' x + expGen β' y = 2 * expGen β' r) : β' = β := by
  -- levels with the exponentials 1, 2, 3 and 4
  have hL : ∀ t : ℝ, 0 < t → expGen β (Real.log t / β) = (t - 1) / β := fun t ht => by
    rw [expGen_of_ne hβ, mul_div_cancel₀ _ hβ, Real.exp_log ht]
  obtain ⟨u, hu⟩ : ∃ u, u = Real.log 2 / β := ⟨_, rfl⟩
  have hu0 : u ≠ 0 := by
    rw [hu]
    exact div_ne_zero (Real.log_pos one_lt_two).ne' hβ
  have h4 : u + u = Real.log 4 / β := by
    rw [hu, show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul two_ne_zero two_ne_zero]
    ring
  have e1 := H 0 (Real.log 3 / β) u (by
    rw [expGen_at_zero, hu, hL 3 three_pos, hL 2 two_pos]
    ring)
  have e2 := H u (u + u) (Real.log 3 / β) (by
    rw [h4, hu, hL 2 two_pos, hL 4 four_pos, hL 3 three_pos]
    ring)
  rw [expGen_at_zero, zero_add] at e1
  rw [expGen_add] at e2
  have hg : expGen β' u ≠ 0 := fun h0 =>
    hu0 ((expGen_strictMono β').injective (h0.trans (expGen_at_zero β').symm))
  have e3 : Real.exp (β' * u) = 2 := by
    refine mul_right_cancel₀ hg ?_
    linarith
  have e4 : β' * u = Real.log 2 := by rw [← e3, Real.log_exp]
  rw [hu] at e4
  have hlog := (Real.log_pos one_lt_two).ne'
  field_simp at e4
  exact e4

/-- **One number for all menus**, for at least three actions, under (R2), (R3), (R5′) and (R7).

* `A`: the actions
* `R`, `Φ`: the reference, and its function (implicit)
* `h`: `Φ` is the function of `R`
* `h2`, `h3`, `h5`, `h7`: (R2), (R3), (R5′) and (R7)
* `a`, `b`, `z`: three actions (implicit)
* `hab`, `haz`, `hbz`: they are different

The result: one number `β` gives the form on every menu; it is the only number that gives it on the
menu of `a` and `b`. -/
theorem LevelMap.exists_unique_gen {R : Ref A} {Φ : List A → (A → ℝ) → ℝ} (h : LevelMap R Φ)
    (h2 : RefNames R) (h3 : RefShift R) (h5 : RefStrict R) (h7 : RefGroups R) {a b z : A}
    (hab : a ≠ b) (haz : a ≠ z) (hbz : b ≠ z) :
    ∃ β : ℝ, (∀ l : List A, l ≠ [] → l.Nodup → ∀ ℓ : A → ℝ,
      (l.map fun x => expGen β (ℓ x)).sum = l.length * expGen β (Φ l ℓ)) ∧
      ∀ β' : ℝ, (∀ ℓ : A → ℝ, expGen β' (ℓ a) + expGen β' (ℓ b) =
        2 * expGen β' (Φ [a, b] ℓ)) → β' = β := by
  classical
  have h3n : [a, b, z].Nodup := by simp [hab, haz, hbz]
  -- one number for a menu and for the two actions `a`, `b`
  have both : ∀ l : List A, l ≠ [] → l.Nodup → ∃ β : ℝ,
      (∀ ℓ : A → ℝ, (l.map fun x => expGen β (ℓ x)).sum = l.length * expGen β (Φ l ℓ)) ∧
      ∀ ℓ : A → ℝ, expGen β (ℓ a) + expGen β (ℓ b) = 2 * expGen β (Φ [a, b] ℓ) := by
    intro l hl hn
    obtain ⟨m, hm⟩ : ∃ m, m = [a, b, z].filter fun x => x ∉ l := ⟨_, rfl⟩
    have hmem : ∀ x ∈ [a, b, z], x ∈ l ++ m := fun x hx => by
      by_cases hxl : x ∈ l
      · exact List.mem_append_left _ hxl
      · refine List.mem_append_right _ ?_
        rw [hm]
        exact List.mem_filter.2 ⟨hx, by simpa using hxl⟩
    have hn' : (l ++ m).Nodup := by
      refine hn.append (hm ▸ h3n.filter _) fun x hx hx' => ?_
      rw [hm] at hx'
      have := (List.mem_filter.1 hx').2
      simp only [decide_eq_true_eq] at this
      exact this hx
    have hlen : 3 ≤ (l ++ m).length := (h3n.subperm hmem).length_le
    obtain ⟨β, hβ⟩ := h.exists_gen h2 h3 h5 h7 hn' hlen
    refine ⟨β, h.gen_part h7 hl hn' hβ, fun ℓ => ?_⟩
    -- the menu with `a` and `b` in front
    obtain ⟨k, hk⟩ : ∃ k, ([a, b] ++ k).Perm (l ++ m) := by
      have hb : b ∈ (l ++ m).erase a := (List.mem_erase_of_ne hab.symm).2 (hmem b (by simp))
      exact ⟨((l ++ m).erase a).erase b, ((List.perm_cons_erase hb).symm.cons a).trans
        (List.perm_cons_erase (hmem a (by simp))).symm⟩
    have hkn : ([a, b] ++ k).Nodup := hk.nodup_iff.2 hn'
    have hne : l ++ m ≠ [] := fun e => by simp [e] at hlen
    have e := h.gen_part h7 (l := [a, b]) (m := k) (List.cons_ne_nil _ _) hkn (β := β)
      (fun ℓ => by rw [(hk.map _).sum_eq, hβ, h.perm h2 hne hn' hk, hk.length_eq]) ℓ
    simpa using e
  have huniq : ∀ β β' : ℝ,
      (∀ ℓ : A → ℝ, expGen β (ℓ a) + expGen β (ℓ b) = 2 * expGen β (Φ [a, b] ℓ)) →
      (∀ ℓ : A → ℝ, expGen β' (ℓ a) + expGen β' (ℓ b) = 2 * expGen β' (Φ [a, b] ℓ)) →
      β' = β := by
    intro β β' h1 h1'
    have H : ∀ γ γ' : ℝ,
        (∀ ℓ : A → ℝ, expGen γ (ℓ a) + expGen γ (ℓ b) = 2 * expGen γ (Φ [a, b] ℓ)) →
        (∀ ℓ : A → ℝ, expGen γ' (ℓ a) + expGen γ' (ℓ b) = 2 * expGen γ' (Φ [a, b] ℓ)) →
        ∀ x y r, expGen γ x + expGen γ y = 2 * expGen γ r →
          expGen γ' x + expGen γ' y = 2 * expGen γ' r := by
      intro γ γ' h1 h1' x y r he
      have e := h1 fun t => if t = a then x else y
      have e' := h1' fun t => if t = a then x else y
      simp only [ite_true, ite_eq_right hab.symm] at e e'
      have er : r = Φ [a, b] fun t => if t = a then x else y :=
        (expGen_strictMono γ).injective (mul_left_cancel₀ two_ne_zero (he.symm.trans e))
      rw [er, e']
    by_cases hβ : β = 0
    · by_cases hβ' : β' = 0
      · rw [hβ, hβ']
      · exact (expGen_two_inj hβ' (H β' β h1' h1)).symm
    · exact expGen_two_inj hβ (H β β' h1 h1')
  obtain ⟨β, -, hβ⟩ := both [a, b] (List.cons_ne_nil _ _) (by simp [hab])
  refine ⟨β, fun l hl hn => ?_, fun β' h' => huniq β β' hβ h'⟩
  obtain ⟨γ, hγ, hγ'⟩ := both l hl hn
  rw [huniq β γ hβ hγ'] at hγ
  exact hγ

/-! ### The characterisations -/

/-- **A group that counts as many times as it has actions**: at least three actions. A reference
meets (R1), (R2), (R3), (R4), (R5′) and (R7) if and only if it is the soft mean of the levels with
one real number `β` (the plain mean for `β = 0`); and there is only one such number.

* `A`: the actions
* `hA`: there are three different actions
* `R`: the reference

The result is the equivalence. -/
theorem refGroups_iff (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) (R : Ref A) :
    (RefOne R ∧ RefLevels R ∧ RefNames R ∧ RefShift R ∧ RefStrict R ∧ RefGroups R) ↔
      ∃! β : ℝ, SameRef R (expMeanAt β) := by
  constructor
  · rintro ⟨h1, h4, h2, h3, h5, h7⟩
    obtain ⟨a, b, z, hab, haz, hbz⟩ := hA
    obtain ⟨Φ, h⟩ := exists_levelMap h1 h4
    obtain ⟨β, hβ, hu⟩ := h.exists_unique_gen h2 h3 h5 h7 hab haz hbz
    refine ⟨β, fun c hc r => ?_, fun β' h' => hu β' fun ℓ => ?_⟩
    · rw [h.eq c hc r]
      show _ ↔ r = expMean β c.menu c.after
      rw [(expMean_iff β hc.ne_nil _ _).2 (hβ _ hc.ne_nil hc.nodup c.after)]
    · have hn : [a, b].Nodup := by simp [hab]
      have hp := plainPoint_ok (List.cons_ne_nil a [b]) hn ℓ
      have e := (expMean_iff β' (List.cons_ne_nil a [b]) ℓ _).1
        ((h' _ hp _).1 (h.allowed (List.cons_ne_nil a [b]) hn ℓ))
      simpa using e
  · rintro ⟨β, h, -⟩
    obtain ⟨h1, h4, h2, h3, h5, h7⟩ := expMeanAt_axioms (A := A) β
    exact ⟨h.symm.refOne h1, h.symm.refLevels h4, h.symm.refNames h2, h.symm.refShift h3,
      h.symm.refStrict h5, h.symm.refGroups h7⟩

/-- **The soft mean, characterised**: at least three actions. A reference meets (R1), (R2), (R3),
(R4), (R5′), (R7) and (R21), it lies above the plain mean where two levels differ, if and only if it
is `(1/β) log ((Σ_a e^(β ℓ a))/n)` with a number `β > 0`; and there is only one such number.

* `A`: the actions
* `hA`: there are three different actions
* `R`: the reference

The result is the equivalence. -/
theorem softMean_iff (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) (R : Ref A) :
    (RefOne R ∧ RefLevels R ∧ RefNames R ∧ RefShift R ∧ RefStrict R ∧ RefGroups R ∧
      RefAboveMean R) ↔ ∃! β : ℝ, 0 < β ∧ SameRef R (expMeanAt β) := by
  classical
  constructor
  · rintro ⟨h1, h4, h2, h3, h5, h7, h21⟩
    obtain ⟨β, hβ, hu⟩ := (refGroups_iff hA R).1 ⟨h1, h4, h2, h3, h5, h7⟩
    refine ⟨β, ⟨?_, hβ⟩, fun β' h' => hu β' h'.2⟩
    obtain ⟨a, b, -, hab, -, -⟩ := hA
    obtain ⟨ℓ, ha, hb⟩ : ∃ ℓ : A → ℝ, ℓ a = 0 ∧ ℓ b = 1 :=
      ⟨fun t => if t = a then 0 else 1, ite_eq_left rfl, ite_eq_right hab.symm⟩
    have hd : ℓ a ≠ ℓ b := by rw [ha, hb]; exact zero_ne_one
    have hp := plainPoint_ok (List.cons_ne_nil a [b]) (by simp [hab]) ℓ
    have e : ([a, b].map ℓ).sum / ([a, b].length : ℝ) < expMean β [a, b] ℓ :=
      h21 _ hp ⟨a, by simp [plainPoint], b, by simp [plainPoint], hd⟩ _ ((hβ _ hp _).2 rfl)
    by_contra h0
    rcases (not_lt.1 h0).lt_or_eq with h0 | h0
    · have e' := mean_lt_expMean h0.ne (l := [a, b]) (by simp) (by simp) hd
      exact lt_asymm e ((mul_lt_mul_left_of_neg h0).1 e')
    · rw [h0, expMean, ite_eq_left rfl] at e
      exact lt_irrefl _ e
  · rintro ⟨β, ⟨hβ, h⟩, -⟩
    have hu : ∃! β : ℝ, SameRef R (expMeanAt β) := by
      obtain ⟨h1, h4, h2, h3, h5, h7⟩ := expMeanAt_axioms (A := A) β
      exact (refGroups_iff hA R).1 ⟨h.symm.refOne h1, h.symm.refLevels h4, h.symm.refNames h2,
        h.symm.refShift h3, h.symm.refStrict h5, h.symm.refGroups h7⟩
    obtain ⟨h1, h4, h2, h3, h5, h7⟩ := (refGroups_iff hA R).2 hu
    refine ⟨h1, h4, h2, h3, h5, h7, ?_⟩
    rintro c hc ⟨a, ha, b, hb, hd⟩ r hr
    have e : r = expMean β c.menu c.after := (h c hc r).1 hr
    rw [e]
    exact lt_of_mul_lt_mul_left (mean_lt_expMean hβ.ne' ha hb hd) hβ.le

end SafeAgents.Constrained

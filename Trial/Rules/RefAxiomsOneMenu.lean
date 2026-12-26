import Trial.Rules.RefAxiomsSoftMean

/-!
# Groups that keep their size: the reference on one menu (trial)

Second part of the characterisation of the soft mean as a reference
(`Trial/Rules/RefAxiomsGroups.lean`), with the axioms of `Trial/Rules/RefAxioms.lean`.

* **`LevelMap.exists_gen`**: on a menu of at least three actions, a reference with (R1), (R4) (one
  number, levels only), (R2) (names), (R3) (a common shift), (R5′) (strictly monotone) and (R7) (a
  group counts as many times as it has actions) solves `Σ_a g (ℓ a) = n g r` with `g = expGen β`,
  for some number `β`, here still one for each menu.
* `LevelMap.lt_iff_group`: a common action does not matter for a comparison of two sets of levels;
  that is what the classical theorem on sums of functions needs. Continuity is not asked; it
  follows from (R3) and (R5′).

Quoted: the classical theorem, `quasiArithRepSeq_holds`, proved in the repository, through
`exists_mean_form` (`Trial/Rules/RefAxiomsForm.lean`).

**Status**: proved with the standard axioms only; no `sorry`; no new definition.
-/

namespace SafeAgents.Constrained

variable {A : Type}

namespace LevelMap

variable {R : Ref A} {Φ : List A → (A → ℝ) → ℝ}

/-- (R5′) gives (R5) for the function.

* `A`, `R`, `Φ`, `h`: the actions, the reference, its function (implicit), and the proof of it
* `h5`: (R5′)
* `l`: the menu (implicit)
* `hl`, `hn`: it is not empty, and no action is listed twice
* `ℓ`, `ℓ'`: the levels before and after (implicit)
* `hle`: no level on the menu falls

The result is that the value does not fall. -/
theorem mono_of_strict (h : LevelMap R Φ) (h5 : RefStrict R) {l : List A} (hl : l ≠ [])
    (hn : l.Nodup) {ℓ ℓ' : A → ℝ} (hle : ∀ a ∈ l, ℓ a ≤ ℓ' a) : Φ l ℓ ≤ Φ l ℓ' := by
  by_cases hlt : ∃ a ∈ l, ℓ a < ℓ' a
  · exact (h.strict h5 hl hn hle hlt).le
  · push Not at hlt
    exact (h.reads l hl hn ℓ ℓ' fun a ha => le_antisymm (hle a ha) (hlt a ha)).le

/-- where all levels are 0, the value is 0, under (R3) and (R7).

* `A`, `R`, `Φ`, `h`, `l`, `hl`, `hn`: as in `mono_of_strict`
* `h3`, `h7`: (R3) and (R7)

The result is `Φ l 0 = 0`. -/
theorem at_zero (h : LevelMap R Φ) (h3 : RefShift R) (h7 : RefGroups R) {l : List A} (hl : l ≠ [])
    (hn : l.Nodup) : Φ l (fun _ => 0) = 0 := by
  have hn' : (l ++ []).Nodup := by rwa [List.append_nil]
  have e := h.groups h7 (m := []) hl hn' (ℓ := fun _ => 0) (ℓ' := fun _ => Φ l fun _ => 0)
    (fun _ _ => rfl) (fun _ hb => absurd hb List.not_mem_nil)
  rw [List.append_nil] at e
  have e1 := h.shift h3 hl hn (fun _ => 0) (Φ l fun _ => 0)
  simp only [zero_add] at e1
  linarith

/-- a common last action does not matter for a comparison, under (R5′) and (R7).

* `A`, `R`, `Φ`, `h`, `h5`, `ℓ`, `ℓ'`: as in `mono_of_strict`
* `h7`: (R7)
* `l`: the other actions (implicit)
* `d`: the common action (implicit)
* `hl`, `hn`: `l` is not empty, and no action is listed twice
* `hd`: the common action has the same level both times

The result: the values on the whole menu compare as those of the other actions. -/
theorem lt_iff_group (h : LevelMap R Φ) (h5 : RefStrict R) (h7 : RefGroups R) {l : List A} {d : A}
    (hl : l ≠ []) (hn : (l ++ [d]).Nodup) {ℓ ℓ' : A → ℝ} (hd : ℓ d = ℓ' d) :
    Φ (l ++ [d]) ℓ < Φ (l ++ [d]) ℓ' ↔ Φ l ℓ < Φ l ℓ' := by
  classical
  have hdl : d ∉ l := fun h' => (List.disjoint_of_nodup_append hn) h' (by simp)
  have hne : l ++ [d] ≠ [] := by simp
  -- the levels after the replacement of `l` by its value
  have e : ∀ k : A → ℝ, Φ (l ++ [d]) (fun a => if a ∈ l then Φ l k else k a) = Φ (l ++ [d]) k :=
    fun k => h.groups h7 hl hn (fun a ha => ite_eq_left ha) fun b hb => ite_eq_right fun hbl =>
      hdl (List.mem_singleton.1 hb ▸ hbl)
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil l hl
  have key : ∀ k k' : A → ℝ, k d = k' d → Φ l k < Φ l k' → Φ (l ++ [d]) k < Φ (l ++ [d]) k' :=
    fun k k' hk hlt => by
      rw [← e k, ← e k']
      refine h.strict h5 hne hn (fun b hb => ?_) ⟨a, List.mem_append_left _ ha, ?_⟩
      · rcases List.mem_append.1 hb with hb | hb
        · rw [ite_eq_left hb, ite_eq_left hb]
          exact hlt.le
        · rw [List.mem_singleton.1 hb, ite_eq_right hdl, ite_eq_right hdl, hk]
      · rw [ite_eq_left ha, ite_eq_left ha]
        exact hlt
  refine ⟨fun hlt => ?_, key ℓ ℓ' hd⟩
  rcases lt_trichotomy (Φ l ℓ) (Φ l ℓ') with h0 | h0 | h0
  · exact h0
  · refine absurd hlt (not_lt.2 (le_of_eq ?_))
    rw [← e ℓ, ← e ℓ', h0]
    refine h.reads _ hne hn _ _ fun b hb => ?_
    rcases List.mem_append.1 hb with hb | hb
    · rw [ite_eq_left hb, ite_eq_left hb]
    · rw [List.mem_singleton.1 hb, ite_eq_right hdl, ite_eq_right hdl, hd]
  · exact absurd hlt (key ℓ' ℓ hd.symm h0).not_gt

/-- **The form on one menu** of at least three actions, under (R2), (R3), (R5′) and (R7).

* `A`, `R`, `Φ`, `h`, `hn`: as in `mono_of_strict`
* `h2`, `h3`, `h5`, `h7`: (R2), (R3), (R5′) and (R7)
* `l`: the menu (implicit)
* `hl`: it has at least three actions

The result is a number `β` with `Σ_a g (ℓ a) = n g (Φ l ℓ)` for `g = expGen β`. -/
theorem exists_gen (h : LevelMap R Φ) (h2 : RefNames R) (h3 : RefShift R) (h5 : RefStrict R)
    (h7 : RefGroups R) {l : List A} (hn : l.Nodup) (hl : 3 ≤ l.length) :
    ∃ β : ℝ, ∀ ℓ : A → ℝ,
      (l.map fun a => expGen β (ℓ a)).sum = l.length * expGen β (Φ l ℓ) := by
  classical
  have hne : l ≠ [] := fun e => by simp [e] at hl
  -- the levels with given values on the menu
  obtain ⟨E, hE⟩ : ∃ E : (Fin l.length → ℝ) → A → ℝ, ∀ x (i : Fin l.length), E x l[i] = x i := by
    refine ⟨fun x a => if ha : a ∈ l then x ⟨l.idxOf a, List.idxOf_lt_length_iff.2 ha⟩ else 0,
      fun x i => ?_⟩
    have hi : l[i] ∈ l := List.getElem_mem _
    beta_reduce
    rw [dite_eq_left hi]
    exact congrArg x (Fin.ext (hn.idxOf_getElem i.1 i.2))
  have hEl : ∀ a ∈ l, ∃ i : Fin l.length, l[i] = a := fun a ha => by
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem ha
    exact ⟨⟨i, hi⟩, e⟩
  have hinj : ∀ i j : Fin l.length, l[i] = l[j] → i = j := fun i j e =>
    Fin.ext ((hn.getElem_inj_iff).1 e)
  have hle : ∀ x y : Fin l.length → ℝ, (∀ i, x i ≤ y i) → Φ l (E x) ≤ Φ l (E y) := fun x y hxy =>
    h.mono_of_strict h5 hne hn fun a ha => by
      obtain ⟨i, rfl⟩ := hEl a ha
      rw [hE, hE]
      exact hxy i
  have hs : ∀ (x : Fin l.length → ℝ) (d : ℝ), Φ l (E fun i => x i + d) = Φ l (E x) + d :=
    fun x d => by
      rw [← h.shift h3 hne hn]
      refine h.reads l hne hn _ _ fun a ha => ?_
      obtain ⟨i, rfl⟩ := hEl a ha
      rw [hE, hE]
  have hc : Continuous fun x => Φ l (E x) := by
    refine (LipschitzWith.of_le_add fun x y => ?_).continuous
    rw [← hs]
    refine hle _ _ fun i => ?_
    have := (Real.dist_eq (x i) (y i) ▸ dist_le_pi_dist x y i : |x i - y i| ≤ dist x y)
    linarith [le_abs_self (x i - y i)]
  -- the action `l[i]` comes last
  have hrest : ∀ i : Fin l.length, (l.erase l[i] ++ [l[i]]).Perm l := fun i =>
    (List.perm_append_comm (l₂ := [l[i]])).trans (List.perm_cons_erase (List.getElem_mem _)).symm
  have hrest' : ∀ i : Fin l.length, l.erase l[i] ≠ [] := fun i e => by
    have := (hrest i).length_eq
    rw [e] at this
    simp at this
    omega
  have hred : ∀ (i : Fin l.length) (x y : Fin l.length → ℝ) (a : ℝ),
      Φ l (E (Function.update x i a)) < Φ l (E (Function.update y i a)) ↔
        Φ (l.erase l[i]) (E x) < Φ (l.erase l[i]) (E y) := fun i x y a => by
    have hn' := (hrest i).nodup_iff.2 hn
    have hx : ∀ z : Fin l.length → ℝ, Φ (l.erase l[i]) (E (Function.update z i a)) =
        Φ (l.erase l[i]) (E z) := fun z =>
      h.reads _ (hrest' i) hn'.of_append_left _ _ fun b hb => by
        obtain ⟨j, rfl⟩ := hEl b (List.mem_of_mem_erase hb)
        have hji : j ≠ i := fun e => (hn.not_mem_erase) (e ▸ hb)
        rw [hE, hE, Function.update_of_ne hji]
    rw [← h.perm h2 hne hn (hrest i), ← h.perm h2 hne hn (hrest i),
      h.lt_iff_group h5 h7 (hrest' i) hn' (by
        rw [hE, hE, Function.update_self, Function.update_self]), hx, hx]
  obtain ⟨β, hβ⟩ := exists_mean_form hl hc
    (fun i x a b hab => h.strict h5 hne hn (fun u hu => by
        obtain ⟨j, rfl⟩ := hEl u hu
        rw [hE, hE]
        by_cases hji : j = i
        · subst hji
          rw [Function.update_self, Function.update_self]
          exact hab.le
        · rw [Function.update_of_ne hji, Function.update_of_ne hji])
      ⟨l[i], List.getElem_mem _, by rwa [hE, hE, Function.update_self, Function.update_self]⟩)
    (fun i x y a b => (hred i x y a).trans (hred i x y b).symm) hs
    (by
      refine (h.reads l hne hn _ (fun _ => 0) fun a ha => ?_).trans (h.at_zero h3 h7 hne hn)
      obtain ⟨i, rfl⟩ := hEl a ha
      rw [hE])
    (fun i j => by
      have hp : l.Perm (l.map (Equiv.swap l[i] l[j])) := by
        refine (List.perm_ext_iff_of_nodup hn (hn.map (Equiv.injective _))).2 fun a => ?_
        have hsw : ∀ b ∈ l, Equiv.swap l[i] l[j] b ∈ l := fun b hb => by
          rw [Equiv.swap_apply_def]
          split_ifs
          · exact List.getElem_mem _
          · exact List.getElem_mem _
          · exact hb
        refine ⟨fun ha => List.mem_map.2 ⟨_, hsw a ha, Equiv.swap_apply_self _ _ _⟩, fun ha => ?_⟩
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
        exact hsw b hb
      rw [← h.names h2 hne hn _ hp (E (Function.update (fun _ => 0) i 1))]
      refine h.reads l hne hn _ _ fun a ha => ?_
      obtain ⟨k, rfl⟩ := hEl a ha
      rw [Equiv.symm_swap, Equiv.swap_apply_def]
      split_ifs with h1 h1'
      · rw [hE, hE, hinj _ _ h1]
        by_cases hij : i = j
        · rw [hij]
        · rw [Function.update_of_ne hij, Function.update_of_ne (Ne.symm hij)]
      · rw [hE, hE, hinj _ _ h1', Function.update_self, Function.update_self]
      · rw [hE, hE, Function.update_of_ne fun e => h1 (by rw [e]),
          Function.update_of_ne fun e => h1' (by rw [e])])
  refine ⟨β, fun ℓ => ?_⟩
  have e := hβ fun i => ℓ l[i]
  have e1 : Φ l (E fun i => ℓ l[i]) = Φ l ℓ := h.reads l hne hn _ _ fun a ha => by
    obtain ⟨i, rfl⟩ := hEl a ha
    rw [hE]
  rw [e1] at e
  rw [← e]
  exact (Fin.sum_univ_fun_getElem l fun a => expGen β (ℓ a)).symm

end LevelMap

end SafeAgents.Constrained

import Trial.Rules.ConstrainedFormIndep

/-!
# That names do not matter follows from the other axioms of the form (trial)

`Trial/Rules/ConstrainedFormIndep.lean` shows for each axiom at a given reference but (D2) a rule
that breaks only this one. For (D2) there is none:

* **`names_of_rest`**: with at least three actions (D3), (D4) and (K8) at a given reference
  (`ParetoMono`) give (D2). By (K8), read in both directions, two actions with the same data have
  the same probability in one menu. By (D4) the ratio of two probabilities does not depend on the
  rest of the menu. So in a menu of three one action of a pair can be replaced by another one with
  the same data, and every pair of different actions is reached from every other in this way.
* **`shortfallForm_of_six`**: therefore the six other axioms are enough for the form.

**Status**: every theorem is proved with the standard axioms only; no `sorry`.
-/

namespace SafeAgents.Constrained

variable {A V : Type}

/-- **The ratio of two probabilities depends only on the data of the two actions and on which two
actions they are.**

* `A`, `V`: the actions, and the type of the data
* `R`: the rule
* `hR`, `h3`, `h4`: it obeys the laws of a rule, (D3) and (D4)

The result is a function `f` of two actions and two data, such that in every menu with `a` and `b`
the probability of `a` is `f a b` (at the data of `a` and `b`) times the probability of `b`. -/
theorem exists_pair_ratio {R : DataRule V A} (hR : R.IsRuleOn Set.univ)
    (h3 : AxiomD3 Set.univ R) (h4 : AxiomD4 Set.univ R) :
    ∃ f : A → A → V → V → ℝ, ∀ (a b : A) (l : List A) (x : A → V), a ≠ b →
      IsMenu Set.univ l x → a ∈ l → b ∈ l →
        actProb R l x a = f a b (x a) (x b) * actProb R l x b := by
  classical
  refine ⟨fun a b y z => actProb R [a, b] (fun c => if c = a then y else z) a /
    actProb R [a, b] (fun c => if c = a then y else z) b, fun a b l x hab hm ha hb => ?_⟩
  have hp : IsMenu Set.univ [a, b] x := isMenu_pair hab (Set.mem_univ _) (Set.mem_univ _)
  have hx : ∀ c ∈ [a, b], x c = if c = a then x a else x b := fun c hc => by
    rcases List.mem_pair.1 hc with rfl | rfl
    · exact (ite_eq_left rfl).symm
    · exact (ite_eq_right hab.symm).symm
  have hb2 : b ∈ [a, b] := List.mem_cons_of_mem _ (List.mem_singleton_self _)
  have h := h4 l [a, b] x hm hp a b ha hb List.mem_cons_self hb2
  show _ = actProb R [a, b] (fun c => if c = a then x a else x b) a /
    actProb R [a, b] (fun c => if c = a then x a else x b) b * _
  rw [← hR.actProb_congr hp hx a, ← hR.actProb_congr hp hx b, div_mul_eq_mul_div,
    eq_div_iff (h3 _ _ hp b hb2).ne', h, mul_comm]

/-- **If actions with the same data are equally probable within every menu, the names do not matter**,
for a rule with (D3) and (D4) and at least three actions.

* `A`, `V`: the actions, and the type of the data
* `R`: the rule
* `hA`: there are three different actions
* `hR`, `h3`, `h4`: `R` obeys the laws of a rule, (D3) and (D4)
* `heq`: in every menu two actions with the same data have the same probability

The result is (D2). -/
theorem names_of_same {R : DataRule V A} (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z)
    (hR : R.IsRuleOn Set.univ) (h3 : AxiomD3 Set.univ R) (h4 : AxiomD4 Set.univ R)
    (heq : ∀ (l : List A) (x : A → V), IsMenu Set.univ l x → ∀ a ∈ l, ∀ b ∈ l, x a = x b →
      actProb R l x a = actProb R l x b) : AxiomD2 Set.univ R := by
  classical
  obtain ⟨f, hf⟩ := exists_pair_ratio hR h3 h4
  have hm3 : ∀ (a b c : A) (x : A → V), a ≠ b → a ≠ c → b ≠ c →
      IsMenu Set.univ [a, b, c] x := fun a b c x h1 h2 h3 =>
    ⟨List.cons_ne_nil _ _, by simp [h1, h2, h3], fun _ _ => Set.mem_univ _⟩
  -- replace the second action of a pair
  have hsnd : ∀ (a b c : A) (y z : V), a ≠ b → a ≠ c → f a b y z = f a c y z := by
    intro a b c y z hab hac
    by_cases hbc : b = c
    · rw [hbc]
    let x : A → V := fun w => if w = a then y else z
    have ea : x a = y := ite_eq_left rfl
    have eb : x b = z := ite_eq_right hab.symm
    have ec : x c = z := ite_eq_right hac.symm
    have hm := hm3 a b c x hab hac hbc
    have h1 := hf a b _ x hab hm (by simp) (by simp)
    have h2 := hf a c _ x hac hm (by simp) (by simp)
    rw [heq _ x hm c (by simp) b (by simp) (by rw [eb, ec]), h1, ea, eb, ec] at h2
    exact mul_right_cancel₀ (h3 _ x hm b (by simp)).ne' h2
  -- replace the first action of a pair
  have hfst : ∀ (a b c : A) (y z : V), a ≠ b → c ≠ b → f a b y z = f c b y z := by
    intro a b c y z hab hcb
    by_cases hac : a = c
    · rw [hac]
    let x : A → V := fun w => if w = b then z else y
    have ea : x a = y := ite_eq_right hab
    have eb : x b = z := ite_eq_left rfl
    have ec : x c = y := ite_eq_right hcb
    have hm := hm3 a b c x hab hac hcb.symm
    have h1 := hf a b _ x hab hm (by simp) (by simp)
    have h2 := hf c b _ x hcb hm (by simp) (by simp)
    rw [heq _ x hm c (by simp) a (by simp) (by rw [ea, ec]), h1, ea, eb, ec] at h2
    exact mul_right_cancel₀ (h3 _ x hm b (by simp)).ne' h2
  -- any pair of different actions has the same ratio at the same data
  have hall : ∀ (a b a' b' : A) (y z : V), a ≠ b → a' ≠ b' → f a b y z = f a' b' y z := by
    intro a b a' b' y z hab hab'
    by_cases h : a' = b
    · subst h
      obtain ⟨c, hca, hcb⟩ := exists_third_action hA a a'
      rw [hsnd a a' c y z hab hca.symm, hfst a c a' y z hca.symm hcb.symm,
        hsnd a' c b' y z hcb.symm hab']
    · rw [hfst a b a' y z hab h, hsnd a' b b' y z h hab']
  intro σ l l' x x' hm hm' hp hd a ha
  have hinj : ∀ b ∈ l, ∀ c ∈ l, σ b = σ c → b = c := fun b hb c hc e =>
    List.inj_on_of_nodup_map (hp.nodup_iff.1 hm'.nodup) hb hc e
  have hmem : ∀ b ∈ l, σ b ∈ l' := fun b hb => hp.mem_iff.2 (List.mem_map_of_mem hb)
  have hpos := (h3 l x hm a ha).ne'
  -- the probabilities in the two menus differ by one factor
  have hk : ∀ b ∈ l, actProb R l' x' (σ b) =
      actProb R l' x' (σ a) / actProb R l x a * actProb R l x b := by
    intro b hb
    by_cases hba : b = a
    · rw [hba, div_mul_cancel₀ _ hpos]
    · have hσ : σ b ≠ σ a := fun e => hba (hinj b hb a ha e)
      rw [hf (σ b) (σ a) l' x' hσ hm' (hmem b hb) (hmem a ha), hd b hb, hd a ha,
        hf b a l x hba hm hb ha, hall (σ b) (σ a) b a _ _ hσ hba]
      field_simp
  -- which is one, since both sum to one
  have h1 : (l.map fun b => actProb R l' x' (σ b)).sum = 1 := by
    have h := hR.sum_actProb hm'
    rw [(hp.map (actProb R l' x')).sum_eq, List.map_map] at h
    exact h
  rw [List.map_congr_left hk, List.sum_map_mul_left, hR.sum_actProb hm, mul_one,
    div_eq_one_iff_eq hpos] at h1
  exact h1

/-- **In the menus of a Pareto monotone rule with (D3) and (D4) the names do not matter.**

* `A`: the actions
* `R`: the rule
* `hA`: there are three different actions
* `hR`, `h3`, `h4`, `h8`: `R` obeys the laws of a rule, (D3), (D4) and (K8) at a given reference

The result is (D2). -/
theorem names_of_rest {R : DataRule (ℝ × ℝ) A} (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z)
    (hR : R.IsRuleOn Set.univ) (h3 : AxiomD3 Set.univ R) (h4 : AxiomD4 Set.univ R)
    (h8 : ParetoMono R) : AxiomD2 Set.univ R :=
  names_of_same hA hR h3 h4 fun l x hm a ha b hb e =>
    le_antisymm (h8 l x hm b hb a ha (by rw [e]) (by rw [e]))
      (h8 l x hm a ha b hb (by rw [e]) (by rw [e]))

/-- **Six axioms are enough for the form**: (D2) can be left out of the list.

* `A`: the actions
* `t`: the reference
* `R`: the rule
* `hA`: there are three different actions
* `hR`: `R` obeys the laws of a rule on all pairs `(ℓ, q)`
* `h`: it meets all axioms of the list but (D2)

The result is that `R` is the exponential rule with separate terms for assistance, shortfall and
surplus, with some factors `α, b, c ≥ 0`. -/
theorem shortfallForm_of_six {t : ℝ} {R : DataRule (ℝ × ℝ) A}
    (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) (hR : R.IsRuleOn Set.univ)
    (h : ∀ X : FormAxiom, X ≠ .names → X.Holds t R) :
    ∃ α b c : ℝ, 0 ≤ α ∧ 0 ≤ b ∧ 0 ≤ c ∧ SameOn Set.univ R (kinkRule t α b c) := by
  refine (shortfallForm A t R hA hR).1 fun X => ?_
  by_cases hX : X = .names
  · subst hX
    exact names_of_rest hA hR (h .positive nofun) (h .luce nofun) (h .pareto nofun)
  · exact h X hX

end SafeAgents.Constrained

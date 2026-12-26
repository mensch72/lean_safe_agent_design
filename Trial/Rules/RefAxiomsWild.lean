import Trial.Rules.RefAxiomsTwoStepsIndep

/-!
# Trial: The axioms that characterise the soft maximum as a reference are independent of each other

**`refTwoSteps_independent`**: for a type with three different actions and for each of the six
axioms of the characterisation `refTwoSteps_iff` (`Trial/Rules/RefAxiomsTwoSteps.lean`) there is a
reference that meets the other five and not this one. For (R1) it is the reference that allows no
number; four more examples are in `Trial/Rules/RefAxiomsTwoStepsIndep.lean`.

For (R5), monotone, it is `bestBy g`: the level after the best action where `x` counts as better
than `y` if `g y ≤ g x`, for an additive function `g` that is one-to-one and neither monotone nor
antitone (`exists_wild`). Such a `g` uses the axiom of choice. Every monotone or antitone one gives
the best or the worst action.

**Status**: proved with the standard axioms only; no `sorry`. New definition: `bestBy`, an example.
-/

namespace SafeAgents.Constrained

variable {A : Type}

/-- The level after the best action, where `x` counts as better than `y` if `g y ≤ g x`: an example.

* `A`: the actions
* `g`: the function that orders the reals

The result is the reference. -/
def bestBy (g : ℝ → ℝ) : Ref A := fun c r =>
  (∃ a ∈ c.menu, c.after a = r) ∧ ∀ a ∈ c.menu, g (c.after a) ≤ g r

/-- **An additive function that is one-to-one and neither monotone nor antitone.**

The result: such a function; it is negative at 1 and positive at some number between 0 and 1. -/
theorem exists_wild : ∃ g : ℝ → ℝ, Function.Injective g ∧ (∀ x y, g (x + y) = g x + g y) ∧
    g 1 < 0 ∧ ∃ d, 0 < d ∧ d < 1 ∧ 0 < g d := by
  -- a rational part of every real number
  obtain ⟨φ, hφ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap ℚ ℝ)
    (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℝ).injective)
  have hq : ∀ q : ℚ, φ (q : ℝ) = q := fun q => by
    simpa using LinearMap.congr_fun hφ q
  have h1 : φ 1 = 1 := by simpa using hq 1
  -- a positive number with the rational part 0
  obtain ⟨v, hv, hv0⟩ : ∃ v : ℝ, 0 < v ∧ φ v = 0 := by
    have hne : √2 - (φ (√2) : ℝ) ≠ 0 := fun h => irrational_sqrt_two ⟨φ (√2), by linarith⟩
    have h0 : φ (√2 - (φ (√2) : ℝ)) = 0 := by rw [map_sub, hq, sub_self]
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨-(√2 - (φ (√2) : ℝ)), neg_pos.2 h, by rw [map_neg, h0, neg_zero]⟩
    · exact ⟨_, h, h0⟩
  refine ⟨fun x => x - 2 * (φ x : ℝ), fun x y hxy => ?_, fun x y => ?_, ?_, ?_⟩
  · have e : x - y = ((2 * φ (x - y) : ℚ) : ℝ) := by
      have hxy : x - 2 * (φ x : ℝ) = y - 2 * (φ y : ℝ) := hxy
      rw [map_sub]
      push_cast
      linarith
    have e1 : φ (x - y) = 2 * φ (x - y) := by
      conv_lhs => rw [e, hq]
    have e2 : φ (x - y) = 0 := by linarith
    rw [e2, mul_zero, Rat.cast_zero] at e
    linarith
  · simp only [map_add]
    push_cast
    ring
  · simp only [h1]
    norm_num
  · obtain ⟨n, hn⟩ := exists_nat_gt v
    have hn0 : (0 : ℝ) < n := hv.trans hn
    have e : φ (v / n) = 0 := by
      have h : v / n = ((1 / n : ℚ)) • v := by
        rw [Rat.smul_def]
        push_cast
        ring
      rw [h, map_smul, hv0, smul_zero]
    refine ⟨v / n, div_pos hv hn0, (div_lt_one hn0).2 hn, ?_⟩
    show 0 < v / n - 2 * (φ (v / n) : ℝ)
    rw [e, Rat.cast_zero, mul_zero, sub_zero]
    exact div_pos hv hn0

/-- **The best action in another order of the reals** meets all of the six axioms but (R5), if this
order is that of an additive function as in `exists_wild`.

* `A`: the actions
* `a`, `b`: two actions (implicit)
* `hab`: they differ
* `g`: the function (implicit)
* `hg`: it is one-to-one
* `hadd`: it is additive
* `h1`: it is negative at 1
* `hd`: it is positive at some number between 0 and 1

The result is the conjunction. -/
theorem bestBy_twoSteps {a b : A} (hab : a ≠ b) {g : ℝ → ℝ} (hg : Function.Injective g)
    (hadd : ∀ x y, g (x + y) = g x + g y) (h1 : g 1 < 0) (hd : ∃ d, 0 < d ∧ d < 1 ∧ 0 < g d) :
    RefOne (bestBy (A := A) g) ∧ RefLevels (bestBy (A := A) g) ∧ RefNames (bestBy (A := A) g) ∧
      RefShift (bestBy (A := A) g) ∧ ¬ RefMono (bestBy (A := A) g) ∧
      RefTwoSteps (bestBy (A := A) g) := by
  classical
  have h0 : g 0 = 0 := by
    have := hadd 0 0
    rw [add_zero] at this
    linarith
  refine ⟨?_, ?_, ?_, ?_, fun h5 => ?_, ?_⟩
  · intro c hc
    obtain ⟨a, ha, h⟩ := Set.exists_max_image {a | a ∈ c.menu} (fun a => g (c.after a))
      (List.finite_toSet _) (List.exists_mem_of_ne_nil _ hc.ne_nil)
    refine ⟨c.after a, ⟨⟨a, ha, rfl⟩, h⟩, ?_⟩
    rintro r ⟨⟨b, hb, rfl⟩, h'⟩
    exact hg (le_antisymm (h b hb) (h' a ha))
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
      show g (c.after (σ.symm (σ b'))) ≤ g r
      rw [σ.symm_apply_apply]
      exact h2 b' hb'
  · rintro c _ δ r ⟨⟨a, h, h1⟩, h2⟩
    refine ⟨⟨a, h, congrArg (· + δ) h1⟩, fun b hb => ?_⟩
    show g (c.after b + δ) ≤ g (r + δ)
    rw [hadd, hadd]
    exact add_le_add_left (h2 b hb) _
  · obtain ⟨d, hd0, hd1, hd⟩ := hd
    obtain ⟨f, hf, hf'⟩ : ∃ f : ℝ → A → ℝ, (∀ x, f x a = 0) ∧ ∀ x, f x b = x :=
      ⟨fun x t => if t = a then 0 else x, fun x => ite_eq_left rfl, fun x => ite_eq_right hab.symm⟩
    have e := h5 _ (plainPair_ok hab (f d)) (f 1)
      (fun x hx => by
        rcases List.mem_pair.1 hx with rfl | rfl
        · exact (hf d).trans_le (hf 1).ge
        · exact ((hf' d).trans_le hd1.le).trans (hf' 1).ge)
      d 0
      ⟨⟨b, by simp [plainPoint], hf' d⟩, fun x hx => by
        rcases List.mem_pair.1 hx with rfl | rfl
        · show g (f d x) ≤ g d
          rw [hf, h0]
          exact hd.le
        · show g (f d x) ≤ g d
          rw [hf']⟩
      ⟨⟨a, by simp [plainPoint], hf 1⟩, fun x hx => by
        rcases List.mem_pair.1 hx with rfl | rfl
        · show g (f 1 x) ≤ g 0
          rw [hf]
        · show g (f 1 x) ≤ g 0
          rw [hf', h0]
          exact h1.le⟩
    exact absurd e (not_le.2 hd0)
  · rintro c l m z ℓ hl hlm hz ⟨⟨a, ha, h1⟩, h2⟩ hm r r' ⟨⟨b, hb, h3⟩, h4⟩ ⟨⟨d, hd, h5⟩, h6⟩
    have hz' : g (ℓ z) ≤ g r' := h6 z List.mem_cons_self
    refine hg (le_antisymm ?_ ?_)
    · rw [← h5]
      rcases List.mem_cons.1 hd with rfl | hd
      · show g (ℓ d) ≤ g r
        rw [← h1]
        exact h4 a (List.mem_append_left _ ha)
      · show g (ℓ d) ≤ g r
        rw [hm d hd]
        exact h4 d (List.mem_append_right _ hd)
    · rw [← h3]
      rcases List.mem_append.1 hb with hb | hb
      · exact (h2 b hb).trans hz'
      · show g (c.after b) ≤ g r'
        rw [← hm b hb]
        exact h6 b (List.mem_cons_of_mem _ hb)

/-- **The six axioms of `refTwoSteps_iff` are independent**: for each of them there is a reference
that meets the other five and not this one, if there are three different actions.

* `A`: the actions
* `hA`: there are three different actions

The result is the conjunction, in the order (R1), (R4), (R2), (R3), (R5), (R6). -/
theorem refTwoSteps_independent (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) :
    (∃ R : Ref A, ¬ RefOne R ∧ RefLevels R ∧ RefNames R ∧ RefShift R ∧ RefMono R ∧
      RefTwoSteps R) ∧
    (∃ R : Ref A, RefOne R ∧ ¬ RefLevels R ∧ RefNames R ∧ RefShift R ∧ RefMono R ∧
      RefTwoSteps R) ∧
    (∃ R : Ref A, RefOne R ∧ RefLevels R ∧ ¬ RefNames R ∧ RefShift R ∧ RefMono R ∧
      RefTwoSteps R) ∧
    (∃ R : Ref A, RefOne R ∧ RefLevels R ∧ RefNames R ∧ ¬ RefShift R ∧ RefMono R ∧
      RefTwoSteps R) ∧
    (∃ R : Ref A, RefOne R ∧ RefLevels R ∧ RefNames R ∧ RefShift R ∧ ¬ RefMono R ∧
      RefTwoSteps R) ∧
    ∃ R : Ref A, RefOne R ∧ RefLevels R ∧ RefNames R ∧ RefShift R ∧ RefMono R ∧
      ¬ RefTwoSteps R := by
  obtain ⟨a, b, z, hab, haz, hbz⟩ := hA
  obtain ⟨g, hg, hadd, h1, hd⟩ := exists_wild
  exact ⟨⟨fun _ _ => False, fun h => (h _ (plainPair_ok hab fun _ => 0)).exists.elim fun _ h => h,
      fun _ _ _ _ _ _ _ h => h, fun _ _ _ _ _ _ h => h, fun _ _ _ _ h => h,
      fun _ _ _ _ _ _ h => h.elim, fun _ _ _ _ _ _ _ _ h => h.elim⟩,
    ⟨_, stateLevel_twoSteps a ⟨1, 1, 1, 1, 0, 1, 1, 1⟩⟩, ⟨_, firstRef_twoSteps hab⟩,
    ⟨_, sumRef_twoSteps hab⟩, ⟨_, bestBy_twoSteps hab hg hadd h1 hd⟩,
    ⟨_, expMeanAt_zero_twoSteps hab haz hbz⟩⟩

end SafeAgents.Constrained

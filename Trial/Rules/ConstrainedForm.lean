import SafeAgents.Power.Axioms.DecisionRuleChain
import Trial.Power.DecisionFormsCost
import Trial.Rules.ConstrainedFacts

/-!
# The exponential form with a separate shortfall term, at a given reference (trial)

Which axioms force the form of the family `Par.rule P r` at a given reference `t`? A rule reads
there the pair `(ℓ a, q a)` of every action: the long-term power after it, and its assistance value.

**The form.** `kinkRule t α b c` is `π(a) ∝ exp(α q a − b max(0, t − ℓ a) + c max(0, ℓ a − t))`: an
exponential of three separate terms, assistance, the shortfall below the target `t`, and the surplus
above it. The family is of this form, with `α = w β_A`, `b = B + (1 − w) β_P`, `c = (1 − w) β_P`
(`rule_sameOn_kinkRule`). Written with `ℓ` in the place of the surplus the shortfall has the factor
`b − c` (`kinkWeight_eq`).

**The axioms at a given reference.** Beside (D2), names do not matter, (D3), every available action
has a positive probability, and (D4), Luce's axiom:

* `ParetoMono`: (K8) at a given reference;
* (K15) `AxiomK15`: a common summand of all assistance values changes nothing;
* (K16) `AxiomK16`: where no action lies above the target, a common shift of the levels that keeps
  it so changes nothing;
* (K17) `AxiomK17`: the same where no action lies below the target.

**The theorem** `kinkForm_of_axioms`: they force the form, with `α, b, c ≥ 0`. The converse is
`kinkRule_axioms`. `Trial/Rules/ConstrainedFormIndep.lean` states both as one equivalence and gives,
for each axiom but (D2), a rule that breaks only this one. In
`Trial/Rules/ConstrainedFormNames.lean` (D2) is derived from the others.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. The definitions are
for review (plan rule 37).
-/

namespace SafeAgents.Constrained

variable {A V : Type}

/-! ### The form -/

/-- **The weight with a kink at the target**:
`exp(α q − b max(0, t − ℓ) + c max(0, ℓ − t))` for the datum `(ℓ, q)`.

* `t`: the target
* `α`: the factor of assistance
* `b`: the factor of the shortfall
* `c`: the factor of the surplus
* `y`: the datum `(ℓ, q)`

The result is a positive number. -/
noncomputable def kinkWeight (t α b c : ℝ) (y : ℝ × ℝ) : ℝ :=
  Real.exp (α * y.2 - b * max 0 (t - y.1) + c * max 0 (y.1 - t))

/-- **The exponential rule with a separate shortfall term**: the Luce rule with `kinkWeight`.

* `A`: the actions
* `t`, `α`, `b`, `c`: as in `kinkWeight`

The result is a rule that reads pairs of reals. -/
noncomputable def kinkRule (t α b c : ℝ) : DataRule (ℝ × ℝ) A := luceRule (kinkWeight t α b c)

/-! ### The axioms at a given reference -/

/-- **(K8) at a given reference**: of two actions of one menu, one with not less long-term power
after it and not less assistance value has not less probability.

* `A`: the actions
* `R`: the rule

The result is that proposition. -/
def ParetoMono (R : DataRule (ℝ × ℝ) A) : Prop :=
  ∀ l x, IsMenu Set.univ l x → ∀ a ∈ l, ∀ b ∈ l, (x b).1 ≤ (x a).1 → (x b).2 ≤ (x a).2 →
    actProb R l x b ≤ actProb R l x a

/-- **(K15) A common summand of the assistance values changes nothing**: only their differences
count, whatever the levels are.

* `A`: the actions
* `R`: the rule at a given reference

The result is that proposition. -/
def AxiomK15 (R : DataRule (ℝ × ℝ) A) : Prop :=
  ∀ k : ℝ, InvariantUnder Set.univ (fun y => (y.1, y.2 + k)) R

/-- **(K16) Below the target only differences of levels count**: where no action lies above the
target, before and after, a common shift of all levels changes nothing. So a further loss of one
unit has the same effect at every shortfall.

* `A`: the actions
* `t`: the target
* `R`: the rule at the reference `t`

The result is that proposition. -/
def AxiomK16 (t : ℝ) (R : DataRule (ℝ × ℝ) A) : Prop :=
  ∀ k : ℝ, InvariantUnder {y | y.1 ≤ t} (fun y => (y.1 + k, y.2)) R

/-- **(K17) Above the target only differences of levels count**: where no action lies below the
target, before and after, a common shift of all levels changes nothing.

* `A`: the actions
* `t`: the target
* `R`: the rule at the reference `t`

The result is that proposition. -/
def AxiomK17 (t : ℝ) (R : DataRule (ℝ × ℝ) A) : Prop :=
  ∀ k : ℝ, InvariantUnder {y | t ≤ y.1} (fun y => (y.1 + k, y.2)) R

/-! ### The family has the form -/

/-- The weight with the level itself in the place of the surplus: the shortfall then has the factor
`b − c`, and a factor `e^(−c t)` that is common to all actions is split off.

* `t`, `α`, `b`, `c`, `y`: as in `kinkWeight`

The result is that equation. -/
theorem kinkWeight_eq (t α b c : ℝ) (y : ℝ × ℝ) : kinkWeight t α b c y =
    Real.exp (-(c * t)) * Real.exp (α * y.2 - (b - c) * max 0 (t - y.1) + c * y.1) := by
  rw [kinkWeight, ← Real.exp_add]
  congr 1
  rcases le_total t y.1 with h | h
  · rw [max_eq_left (sub_nonpos.2 h), max_eq_right (sub_nonneg.2 h)]
    ring
  · rw [max_eq_right (sub_nonneg.2 h), max_eq_left (sub_nonpos.2 h)]
    ring

/-- **At a given reference the family has the form**, with `α = w β_A`, `b = B + (1 − w) β_P` and
`c = (1 − w) β_P`.

* `A`: the actions
* `P`: the numbers of the rule
* `hP`: `0 < β`
* `r`: the reference

The result is that the two rules agree at every menu. -/
theorem rule_sameOn_kinkRule (P : Par) (hP : 0 < P.beta) (r : ℝ) :
    SameOn Set.univ (P.rule r : DataRule (ℝ × ℝ) A) (kinkRule r (P.weight r * P.betaA)
      (P.penalty r + (1 - P.weight r) * P.betaP) ((1 - P.weight r) * P.betaP)) := by
  rw [rule_eq_luce P hP r]
  refine luceRule_sameOn_of_mul (k := Real.exp ((1 - P.weight r) * P.betaP * r))
    (Real.exp_pos _).ne' fun y _ => ?_
  rw [kinkWeight_eq, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul,
    add_sub_cancel_right]
  rfl

/-! ### Sameness on fewer data -/

/-- Rules that are the same on admissible data are the same on fewer data.

* `V`, `A`: the data and the actions
* `D`, `D'`: two sets of data
* `hD`: the first contains the second
* `R`, `R'`: two rules
* `h`: they are the same on `D`

The result is that they are the same on `D'`. -/
theorem sameOn_mono {D D' : Set V} (hD : D' ⊆ D) {R R' : DataRule V A} (h : SameOn D R R') :
    SameOn D' R R' := fun l x hm => h l x ⟨hm.ne_nil, hm.nodup, fun a ha => hD (hm.mem a ha)⟩

/-! ### The converse: the form meets the axioms -/

/-- **The form meets all axioms**, for all factors that are not negative.

* `A`: the actions
* `t`, `α`, `b`, `c`: the target and the factors
* `hα`, `hb`, `hc`: the factors are not negative

The result is the list of the axioms: positive probabilities, Luce's axiom, (K8), (K15), (K16) and
(K17). -/
theorem kinkRule_axioms (t : ℝ) {α b c : ℝ} (hα : 0 ≤ α) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    AxiomD3 Set.univ (kinkRule t α b c : DataRule (ℝ × ℝ) A) ∧
    AxiomD4 Set.univ (kinkRule t α b c : DataRule (ℝ × ℝ) A) ∧
    ParetoMono (kinkRule t α b c : DataRule (ℝ × ℝ) A) ∧
    AxiomK15 (kinkRule t α b c : DataRule (ℝ × ℝ) A) ∧
    AxiomK16 t (kinkRule t α b c : DataRule (ℝ × ℝ) A) ∧
    AxiomK17 t (kinkRule t α b c : DataRule (ℝ × ℝ) A) := by
  have hv : ∀ y : ℝ × ℝ, 0 < kinkWeight t α b c y := fun y => Real.exp_pos _
  refine ⟨luceRule_axiomD3 fun y _ => hv y, luceRule_axiomD4 _ _,
    fun l x hm a ha a' ha' h1 h2 => ?_,
    fun k => ?_, fun k => ?_, fun k => ?_⟩
  · rw [kinkRule, actProb_luceRule _ hm.nodup _ ha, actProb_luceRule _ hm.nodup _ ha']
    refine div_le_div_of_nonneg_right (Real.exp_le_exp.2 ?_)
      (List.sum_nonneg fun z hz => by
        obtain ⟨d, -, rfl⟩ := List.mem_map.1 hz
        exact (hv _).le)
    have e1 := mul_le_mul_of_nonneg_left h2 hα
    have e2 := mul_le_mul_of_nonneg_left (max_le_max_left 0 (sub_le_sub_left h1 t)) hb
    have e3 := mul_le_mul_of_nonneg_left (max_le_max_left 0 (sub_le_sub_right h1 t)) hc
    linarith
  · refine luceRule_invariant_of_mul (k := Real.exp (α * k)) (Real.exp_pos _).ne' fun y _ _ => ?_
    rw [kinkWeight, kinkWeight, ← Real.exp_add]
    congr 1
    ring
  · refine luceRule_invariant_of_mul (k := Real.exp (b * k)) (Real.exp_pos _).ne' fun y hy hy' => ?_
    have h1 : y.1 ≤ t := hy
    have h2 : y.1 + k ≤ t := hy'
    rw [kinkWeight, kinkWeight, ← Real.exp_add, max_eq_right (by linarith : 0 ≤ t - (y.1 + k)),
      max_eq_right (by linarith : 0 ≤ t - y.1), max_eq_left (by linarith : y.1 + k - t ≤ 0),
      max_eq_left (by linarith : y.1 - t ≤ 0)]
    congr 1
    ring
  · refine luceRule_invariant_of_mul (k := Real.exp (c * k)) (Real.exp_pos _).ne' fun y hy hy' => ?_
    have h1 : t ≤ y.1 := hy
    have h2 : t ≤ y.1 + k := hy'
    rw [kinkWeight, kinkWeight, ← Real.exp_add, max_eq_left (by linarith : t - (y.1 + k) ≤ 0),
      max_eq_left (by linarith : t - y.1 ≤ 0), max_eq_right (by linarith : 0 ≤ y.1 + k - t),
      max_eq_right (by linarith : 0 ≤ y.1 - t)]
    congr 1
    ring

/-! ### The axioms force the form -/

/-- **The axioms force the form at a given reference.** With at least three actions a rule that
meets (D2), (D3), (D4), (K8), (K15), (K16) and (K17) is the exponential rule with separate terms for
assistance, shortfall and surplus.

* `A`: the actions
* `hA`: there are three different actions
* `t`: the target
* `R`: the rule at the reference `t`
* `hR`: it obeys the laws of a rule at all data
* `h2`, `h3`, `h4`: (D2), (D3), (D4)
* `h8`: Pareto monotone
* `h15`, `h16`, `h17`: (K15), (K16), (K17)

The result is factors `α`, `b`, `c`, not negative, such that the rule is `kinkRule t α b c`. -/
theorem kinkForm_of_axioms (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) {t : ℝ}
    {R : DataRule (ℝ × ℝ) A} (hR : R.IsRuleOn Set.univ) (h2 : AxiomD2 Set.univ R)
    (h3 : AxiomD3 Set.univ R) (h4 : AxiomD4 Set.univ R) (h8 : ParetoMono R) (h15 : AxiomK15 R)
    (h16 : AxiomK16 t R) (h17 : AxiomK17 t R) :
    ∃ α b c : ℝ, 0 ≤ α ∧ 0 ≤ b ∧ 0 ≤ c ∧ SameOn Set.univ R (kinkRule t α b c) := by
  obtain ⟨v, hv, hs⟩ := luceForm_of_axioms hA hR h2 h3 h4
  obtain ⟨a₀, b₀, -, hab, -, -⟩ := hA
  have hA2 : ∃ a b : A, a ≠ b := ⟨a₀, b₀, hab⟩
  have hv' : ∀ y, 0 < v y := fun y => hv y (Set.mem_univ y)
  -- the weight is monotone
  have hmono : ∀ y z : ℝ × ℝ, z.1 ≤ y.1 → z.2 ≤ y.2 → v z ≤ v y := by
    intro y z h1 h2'
    obtain ⟨x, hxa, hxb⟩ := exists_pair_data hab y z
    have hm : IsMenu Set.univ [a₀, b₀] x := isMenu_pair hab (Set.mem_univ _) (Set.mem_univ _)
    have ha : a₀ ∈ [a₀, b₀] := List.mem_cons_self
    have hb : b₀ ∈ [a₀, b₀] := List.mem_cons_of_mem _ (List.mem_singleton_self _)
    have h := h8 _ x hm a₀ ha b₀ hb (by rw [hxa, hxb]; exact h1) (by rw [hxa, hxb]; exact h2')
    rw [hs _ x hm a₀ ha, hs _ x hm b₀ hb, (actProb_luceRule_pair v hab x).1,
      (actProb_luceRule_pair v hab x).2, hxa, hxb,
      div_le_div_iff_of_pos_right (add_pos (hv' y) (hv' z))] at h
    exact h
  -- assistance
  have hq : ∀ (k : ℝ) (y z : ℝ × ℝ), v (y.1, y.2 + k) * v z = v (z.1, z.2 + k) * v y := fun k y z =>
    luceRule_ratio_of_invariant hA2 hv (hs.invariantUnder (h15 k)) (Set.mem_univ y) (Set.mem_univ z)
      (Set.mem_univ _) (Set.mem_univ _)
  obtain ⟨α, k₁, hα, hk₁, h1⟩ := shiftRatio_exp (D := Set.univ) (fun _ _ _ _ => Set.mem_univ _)
    (v := fun s => v (t, -s)) (fun s _ => hv' _)
    (fun s _ s' _ h => hmono _ _ le_rfl (neg_le_neg h))
    (fun s _ s' _ d _ => by
      have h := hq (-d) (t, -s) (t, -s')
      show v (t, -(s + d)) * v (t, -s') = v (t, -(s' + d)) * v (t, -s)
      rw [neg_add, neg_add]
      exact h) (Set.mem_univ 0)
  have hsep : ∀ x q : ℝ, v (x, q) = v (x, 0) * Real.exp (α * q) := by
    intro x q
    have h := hq q (x, 0) (t, 0)
    have e0 : v (t, 0) = k₁ := by
      have h' := h1 0 (Set.mem_univ _)
      simpa using h'
    have eq : v (t, 0 + q) = k₁ * Real.exp (α * q) := by
      have h' := h1 (-q) (Set.mem_univ _)
      simp only [neg_neg, mul_neg] at h'
      rw [zero_add]
      exact h'
    have h' : v (x, 0 + q) * v (t, 0) = v (t, 0 + q) * v (x, 0) := h
    rw [e0, eq, zero_add] at h'
    have h'' : v (x, q) * k₁ = v (x, 0) * Real.exp (α * q) * k₁ := by rw [h']; ring
    exact mul_right_cancel₀ hk₁.ne' h''
  -- below the target
  have hlow : ∀ x ∈ Set.Ici (0 : ℝ), ∀ y ∈ Set.Ici (0 : ℝ), ∀ d : ℝ, 0 ≤ d →
      v (t - (x + d), 0) * v (t - y, 0) = v (t - (y + d), 0) * v (t - x, 0) := by
    intro x hx y hy d hd
    have hx' : (0 : ℝ) ≤ x := hx
    have hy' : (0 : ℝ) ≤ y := hy
    have h := luceRule_ratio_of_invariant hA2 (D := {y : ℝ × ℝ | y.1 ≤ t}) (fun z _ => hv' z)
      ((sameOn_mono (Set.subset_univ _) hs).invariantUnder (h16 (-d))) (y := (t - x, 0))
      (z := (t - y, 0)) (show t - x ≤ t by linarith) (show t - y ≤ t by linarith)
      (show t - x + -d ≤ t by linarith) (show t - y + -d ≤ t by linarith)
    have e1 : t - (x + d) = t - x + -d := by ring
    have e2 : t - (y + d) = t - y + -d := by ring
    rw [e1, e2]
    exact h
  obtain ⟨b, k₂, hb, hk₂, h2'⟩ := shiftRatio_exp (D := Set.Ici (0 : ℝ))
    (fun x hx d hd => add_nonneg hx hd) (v := fun d => v (t - d, 0)) (fun d _ => hv' _)
    (fun d _ d' _ h => hmono _ _ (sub_le_sub_left h t) le_rfl) hlow
    (Set.self_mem_Ici (a := (0 : ℝ)))
  -- above the target
  have hhigh : ∀ x ∈ Set.Ici (0 : ℝ), ∀ y ∈ Set.Ici (0 : ℝ), ∀ d : ℝ, 0 ≤ d →
      (v (t + (x + d), 0))⁻¹ * (v (t + y, 0))⁻¹ = (v (t + (y + d), 0))⁻¹ * (v (t + x, 0))⁻¹ := by
    intro x hx y hy d hd
    have hx' : (0 : ℝ) ≤ x := hx
    have hy' : (0 : ℝ) ≤ y := hy
    have h := luceRule_ratio_of_invariant hA2 (D := {y : ℝ × ℝ | t ≤ y.1}) (fun z _ => hv' z)
      ((sameOn_mono (Set.subset_univ _) hs).invariantUnder (h17 d)) (y := (t + x, 0))
      (z := (t + y, 0)) (show t ≤ t + x by linarith) (show t ≤ t + y by linarith)
      (show t ≤ t + x + d by linarith) (show t ≤ t + y + d by linarith)
    rw [← mul_inv, ← mul_inv, ← add_assoc, ← add_assoc]
    exact congrArg _ h
  obtain ⟨c, k₃, hc, hk₃, h3'⟩ := shiftRatio_exp (D := Set.Ici (0 : ℝ))
    (fun x hx d hd => add_nonneg hx hd) (v := fun d => (v (t + d, 0))⁻¹)
    (fun d _ => inv_pos.2 (hv' _))
    (fun d _ d' _ h => inv_anti₀ (hv' _) (hmono _ _ (add_le_add_right h t) le_rfl)) hhigh
    (Set.self_mem_Ici (a := (0 : ℝ)))
  refine ⟨α, b, c, hα, hb, hc, hs.trans (luceRule_sameOn_of_mul (k := v (t, 0)) (hv' _).ne' ?_)⟩
  rintro ⟨x, q⟩ -
  rw [hsep, kinkWeight]
  rcases le_total x t with h | h
  · have e1 : v (x, 0) = k₂ * Real.exp (-(b * (t - x))) := by
      have h' := h2' (t - x) (show (0 : ℝ) ≤ t - x by linarith)
      simpa using h'
    have e2 : v (t, 0) = k₂ := by
      have h' := h2' 0 (Set.self_mem_Ici)
      simpa using h'
    rw [e1, e2, mul_assoc, ← Real.exp_add, max_eq_right (sub_nonneg.2 h),
      max_eq_left (sub_nonpos.2 h)]
    congr 2
    ring
  · have e1 : v (x, 0) = k₃⁻¹ * Real.exp (c * (x - t)) := by
      have h' := h3' (x - t) (show (0 : ℝ) ≤ x - t by linarith)
      simp only [add_sub_cancel] at h'
      rw [← inv_inv (v (x, 0)), h', mul_inv, ← Real.exp_neg, neg_neg]
    have e2 : v (t, 0) = k₃⁻¹ := by
      have h' := h3' 0 (Set.self_mem_Ici)
      simp only [add_zero, mul_zero, neg_zero, Real.exp_zero, mul_one] at h'
      rw [← h', inv_inv]
    rw [e1, e2, mul_assoc, ← Real.exp_add, max_eq_left (sub_nonpos.2 h),
      max_eq_right (sub_nonneg.2 h)]
    congr 2
    ring

end SafeAgents.Constrained

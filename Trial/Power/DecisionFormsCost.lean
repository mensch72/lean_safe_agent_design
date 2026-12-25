import Trial.Power.DecisionForms

/-!
# Which axioms force the power law and the exponential rule (trial; plan task 3.2, question B2)

The characterisations of ruling 71 on rules that read the cost of each action, from the axioms of
`Trial/Power/DecisionAxioms.lean` and Luce's theorem (`Trial/Power/DecisionForms.lean`). All need
at least three actions; none asks continuity.

* **The weight function**: unique up to a positive factor (`luceRule_unique`); what invariance and
  (D6) say of it (`luceRule_ratio_of_invariant`, `luceRule_weight_le`, `luceRule_weight_lt`) and
  the converses (`luceRule_invariant_of_mul`, `luceRule_axiomD6`, `luceRule_axiomD6Strict`).
* **(T2)** `powerForm_iff`: (D2) to (D5) and (D6) hold exactly for the power law `c^(−β)` with
  `β ≥ 0`, and with the strict (D6) exactly for `β > 0` (`powerForm_strict_iff`); `β` is unique
  (`powerLaw_unique`). These are the forms (b) and (c) of question B2.
* **(T3)** `expForm_iff`, `expForm_strict_iff`, `expRule_unique`: the same with (D5′) in place of
  (D5), for the exponential rule `e^(−βc)`.
* **(T4)** `uniformForm_iff`: (D5) and (D5′) together leave only the uniform rule; neither (D6)
  nor any regularity is needed.
* **(D7)** `powerForm_family`: a family of rules with (D7) whose rule at `β = 1` meets (D2) to
  (D6) is the power law with the exponent `k β`, for one constant `k ≥ 0`. Form (c) is `k = 1`,
  form (b) is `k = 1/(ηρ)`; so the axioms leave open exactly the unit of `β`.

**Status**: every theorem is proved in Lean, with the standard axioms only; no `sorry`.
-/

namespace SafeAgents

variable {V A : Type}

/-! ### What the axioms say of the weight function -/

/-- Two different actions can be given any two data.

* `V`, `A`: the data and the actions
* `a`, `b`: the two actions
* `hab`: they differ
* `y`, `z`: the two data

The result is an assignment `e` of data with `e a = y` and `e b = z`. -/
theorem exists_pair_data {a b : A} (hab : a ≠ b) (y z : V) : ∃ e : A → V, e a = y ∧ e b = z := by
  classical
  exact ⟨fun c => if c = a then y else z, by simp, by simp [hab.symm]⟩

/-- The probabilities of a Luce rule at a menu of two actions.

* `V`, `A`: the data and the actions
* `v`: the weight function
* `a`, `b`: the two actions
* `hab`: they differ
* `x`: the data

The result: `v (x a)` and `v (x b)`, each divided by their sum. -/
theorem actProb_luceRule_pair (v : V → ℝ) {a b : A} (hab : a ≠ b) (x : A → V) :
    actProb (luceRule v) [a, b] x a = v (x a) / (v (x a) + v (x b)) ∧
      actProb (luceRule v) [a, b] x b = v (x b) / (v (x a) + v (x b)) := by
  have hn : [a, b].Nodup := by simp [hab]
  have hs : ([a, b].map fun c => v (x c)).sum = v (x a) + v (x b) := by simp
  rw [actProb_luceRule v hn x (by simp), actProb_luceRule v hn x (by simp), hs]
  exact ⟨rfl, rfl⟩

/-- **The weight function is unique up to a positive factor**, for at least two actions.

* `V`, `A`: the data and the actions
* `D`: the admissible data
* `hA`: there are two different actions
* `v`, `v'`: two weight functions
* `hv`, `hv'`: they are positive on `D`
* `h`: their Luce rules are the same on `D`

The result: some `k > 0` with `v' y = k * v y` for all `y` in `D`. -/
theorem luceRule_unique {D : Set V} (hA : ∃ a b : A, a ≠ b) {v v' : V → ℝ}
    (hv : ∀ y ∈ D, 0 < v y) (hv' : ∀ y ∈ D, 0 < v' y)
    (h : SameOn D (luceRule v : DataRule V A) (luceRule v')) :
    ∃ k : ℝ, 0 < k ∧ ∀ y ∈ D, v' y = k * v y := by
  rcases D.eq_empty_or_nonempty with hD | ⟨y₀, hy₀⟩
  · exact ⟨1, one_pos, fun y hy => by rw [hD] at hy; exact hy.elim⟩
  obtain ⟨a, b, hab⟩ := hA
  refine ⟨v' y₀ / v y₀, div_pos (hv' _ hy₀) (hv _ hy₀), fun y hy => ?_⟩
  obtain ⟨e, ea, eb⟩ := exists_pair_data hab y y₀
  have h1 := h [a, b] e (isMenu_pair hab (by rw [ea]; exact hy) (by rw [eb]; exact hy₀)) a
    (by simp)
  rw [(actProb_luceRule_pair v hab e).1, (actProb_luceRule_pair v' hab e).1, ea, eb,
    div_eq_div_iff (add_pos (hv _ hy) (hv _ hy₀)).ne' (add_pos (hv' _ hy) (hv' _ hy₀)).ne'] at h1
  rw [div_mul_eq_mul_div, eq_div_iff (hv _ hy₀).ne']
  linear_combination -h1

/-- Weight functions that differ by a factor give the same rule.

* `V`, `A`: the data and the actions
* `D`: the admissible data
* `v`, `v'`: the weight functions
* `k`: the factor
* `hk`: `k` is not zero
* `h`: `v y = k * v' y` on `D`

The result: the two Luce rules are the same on `D`. -/
theorem luceRule_sameOn_of_mul {D : Set V} {v v' : V → ℝ} {k : ℝ} (hk : k ≠ 0)
    (h : ∀ y ∈ D, v y = k * v' y) : SameOn D (luceRule v : DataRule V A) (luceRule v') := by
  intro l x hm a ha
  rw [actProb_luceRule v hm.nodup x ha, actProb_luceRule v' hm.nodup x ha, h _ (hm.mem a ha),
    List.map_congr_left fun b hb => h _ (hm.mem b hb), List.sum_map_mul_left,
    mul_div_mul_left _ _ hk]

/-- **Invariance is a condition on ratios of weights**, for at least two actions.

* `V`, `A`: the data and the actions
* `D`: the admissible data
* `hA`: there are two different actions
* `v`: the weight function
* `hv`: `v` is positive on `D`
* `T`: the transformation of the data
* `h`: the Luce rule is invariant under `T`
* `y`, `z`: two data
* `hy`, `hz`, `hTy`, `hTz`: they are admissible, before and after `T`

The result: `v (T y) / v (T z) = v y / v z`, multiplied out. -/
theorem luceRule_ratio_of_invariant {D : Set V} (hA : ∃ a b : A, a ≠ b) {v : V → ℝ}
    (hv : ∀ y ∈ D, 0 < v y) {T : V → V} (h : InvariantUnder D T (luceRule v : DataRule V A))
    {y z : V} (hy : y ∈ D) (hz : z ∈ D) (hTy : T y ∈ D) (hTz : T z ∈ D) :
    v (T y) * v z = v (T z) * v y := by
  obtain ⟨a, b, hab⟩ := hA
  obtain ⟨e, ea, eb⟩ := exists_pair_data hab y z
  have h1 := h [a, b] e (isMenu_pair hab (by rw [ea]; exact hy) (by rw [eb]; exact hz))
    (isMenu_pair hab (by rw [ea]; exact hTy) (by rw [eb]; exact hTz)) a (by simp)
  rw [(actProb_luceRule_pair v hab e).1, (actProb_luceRule_pair v hab fun c => T (e c)).1, ea, eb,
    div_eq_div_iff (add_pos (hv _ hTy) (hv _ hTz)).ne' (add_pos (hv _ hy) (hv _ hz)).ne'] at h1
  linear_combination h1

/-- A Luce rule is invariant under a transformation that multiplies all weights by one factor.

* `V`, `A`: the data and the actions
* `D`: the admissible data
* `v`: the weight function
* `T`: the transformation of the data
* `k`: the factor
* `hk`: `k` is not zero
* `h`: `v (T y) = k * v y` for the admissible `y` with `T y` admissible

The result is `InvariantUnder D T (luceRule v)`. -/
theorem luceRule_invariant_of_mul {D : Set V} {v : V → ℝ} {T : V → V} {k : ℝ} (hk : k ≠ 0)
    (h : ∀ y ∈ D, T y ∈ D → v (T y) = k * v y) :
    InvariantUnder D T (luceRule v : DataRule V A) := by
  intro l x hm hm' a ha
  have hb : ∀ b ∈ l, v (T (x b)) = k * v (x b) := fun b hb =>
    h _ (hm.mem b hb) (hm'.mem b hb)
  rw [actProb_luceRule v hm.nodup x ha, actProb_luceRule v hm.nodup (fun b => T (x b)) ha,
    hb a ha, List.map_congr_left hb, List.sum_map_mul_left, mul_div_mul_left _ _ hk]

/-- (D6) for a Luce rule: a lower cost has no lower weight, for at least two actions.

* `V`, `A`: the data and the actions
* `D`: the admissible data
* `hA`: there are two different actions
* `v`: the weight function
* `hv`: `v` is positive on `D`
* `s`: the cost of a datum
* `h`: (D6)
* `y`, `z`: two data
* `hy`, `hz`: they are admissible
* `hyz`: `s y ≤ s z`

The result is `v z ≤ v y`. -/
theorem luceRule_weight_le {D : Set V} (hA : ∃ a b : A, a ≠ b) {v : V → ℝ}
    (hv : ∀ y ∈ D, 0 < v y) {s : V → ℝ} (h : AxiomD6 D s (luceRule v : DataRule V A)) {y z : V}
    (hy : y ∈ D) (hz : z ∈ D) (hyz : s y ≤ s z) : v z ≤ v y := by
  obtain ⟨a, b, hab⟩ := hA
  obtain ⟨e, ea, eb⟩ := exists_pair_data hab y z
  have h1 := h [a, b] e (isMenu_pair hab (by rw [ea]; exact hy) (by rw [eb]; exact hz)) a
    (by simp) b (by simp) (by rw [ea, eb]; exact hyz)
  rw [(actProb_luceRule_pair v hab e).1, (actProb_luceRule_pair v hab e).2, ea, eb] at h1
  exact (div_le_div_iff_of_pos_right (add_pos (hv _ hy) (hv _ hz))).1 h1

/-- The strict (D6) for a Luce rule: a strictly lower cost has a strictly higher weight, for at
least two actions.

* `V`, `A`, `D`, `hA`, `v`, `hv`, `s`, `y`, `z`, `hy`, `hz`: as in `luceRule_weight_le`
* `h`: the strict (D6)
* `hyz`: `s y < s z`

The result is `v z < v y`. -/
theorem luceRule_weight_lt {D : Set V} (hA : ∃ a b : A, a ≠ b) {v : V → ℝ}
    (hv : ∀ y ∈ D, 0 < v y) {s : V → ℝ} (h : AxiomD6Strict D s (luceRule v : DataRule V A))
    {y z : V} (hy : y ∈ D) (hz : z ∈ D) (hyz : s y < s z) : v z < v y := by
  obtain ⟨a, b, hab⟩ := hA
  obtain ⟨e, ea, eb⟩ := exists_pair_data hab y z
  have h1 := h [a, b] e (isMenu_pair hab (by rw [ea]; exact hy) (by rw [eb]; exact hz)) a
    (by simp) b (by simp) (by rw [ea, eb]; exact hyz)
  rw [(actProb_luceRule_pair v hab e).1, (actProb_luceRule_pair v hab e).2, ea, eb] at h1
  exact (div_lt_div_iff_of_pos_right (add_pos (hv _ hy) (hv _ hz))).1 h1

/-- A Luce rule whose weights fall in the cost meets (D6).

* `V`, `A`, `D`, `v`, `s`: as in `luceRule_weight_le`
* `hv`: `v` is positive on `D`
* `h`: a lower cost has no lower weight

The result is `AxiomD6 D s (luceRule v)`. -/
theorem luceRule_axiomD6 {D : Set V} {v : V → ℝ} (hv : ∀ y ∈ D, 0 < v y) {s : V → ℝ}
    (h : ∀ y ∈ D, ∀ z ∈ D, s y ≤ s z → v z ≤ v y) :
    AxiomD6 D s (luceRule v : DataRule V A) := by
  intro l x hm a ha b hb hab
  rw [actProb_luceRule v hm.nodup x ha, actProb_luceRule v hm.nodup x hb]
  exact div_le_div_of_nonneg_right (h _ (hm.mem a ha) _ (hm.mem b hb) hab)
    (sum_map_pos_of_pos hm.ne_nil fun c hc => hv _ (hm.mem c hc)).le

/-- A Luce rule whose weights fall strictly in the cost meets the strict (D6).

* `V`, `A`, `D`, `v`, `s`: as in `luceRule_weight_le`
* `hv`: `v` is positive on `D`
* `h`: a strictly lower cost has a strictly higher weight

The result is `AxiomD6Strict D s (luceRule v)`. -/
theorem luceRule_axiomD6Strict {D : Set V} {v : V → ℝ} (hv : ∀ y ∈ D, 0 < v y) {s : V → ℝ}
    (h : ∀ y ∈ D, ∀ z ∈ D, s y < s z → v z < v y) :
    AxiomD6Strict D s (luceRule v : DataRule V A) := by
  intro l x hm a ha b hb hab
  rw [actProb_luceRule v hm.nodup x ha, actProb_luceRule v hm.nodup x hb]
  exact div_lt_div_of_pos_right (h _ (hm.mem a ha) _ (hm.mem b hb) hab)
    (sum_map_pos_of_pos hm.ne_nil fun c hc => hv _ (hm.mem c hc))

/-! ### The power law and the exponential rule meet their axioms -/

/-- The power law meets (D5).

* `A`: the actions
* `β`: the exponent

The result is `AxiomD5 (powerLaw β)`. -/
theorem powerLaw_axiomD5 (β : ℝ) : AxiomD5 (powerLaw β : DecisionRule ℝ A) := fun k hk =>
  luceRule_invariant_of_mul (k := k ^ (-β)) (Real.rpow_pos_of_pos hk _).ne' fun c hc hc' => by
    rw [powerWeight_of_pos β (c := k * c) hc', powerWeight_of_pos β hc,
      Real.mul_rpow hk.le (le_of_lt (Set.mem_Ioi.1 hc))]

/-- The power law with `β ≥ 0` meets (D6).

* `A`: the actions
* `β`: the exponent
* `hβ`: `β` is not negative

The result is `AxiomD6 costs id (powerLaw β)`. -/
theorem powerLaw_axiomD6 {β : ℝ} (hβ : 0 ≤ β) :
    AxiomD6 costs id (powerLaw β : DecisionRule ℝ A) :=
  luceRule_axiomD6 (fun c _ => powerWeight_pos β c) fun y hy z hz hyz => by
    rw [powerWeight_of_pos β hy, powerWeight_of_pos β hz]
    exact Real.rpow_le_rpow_of_nonpos hy hyz (neg_nonpos.2 hβ)

/-- The power law with `β > 0` meets the strict (D6).

* `A`: the actions
* `β`: the exponent
* `hβ`: `β` is positive

The result is `AxiomD6Strict costs id (powerLaw β)`. -/
theorem powerLaw_axiomD6Strict {β : ℝ} (hβ : 0 < β) :
    AxiomD6Strict costs id (powerLaw β : DecisionRule ℝ A) :=
  luceRule_axiomD6Strict (fun c _ => powerWeight_pos β c) fun y hy z hz hyz => by
    rw [powerWeight_of_pos β hy, powerWeight_of_pos β hz]
    exact Real.rpow_lt_rpow_of_neg hy hyz (neg_lt_zero.2 hβ)

/-- The exponential rule meets (D5′).

* `A`: the actions
* `β`: the parameter

The result is `AxiomD5Shift (expRule β)`. -/
theorem expRule_axiomD5Shift (β : ℝ) : AxiomD5Shift (expRule β : DecisionRule ℝ A) := fun t =>
  luceRule_invariant_of_mul (k := Real.exp (-(β * t))) (Real.exp_pos _).ne' fun c _ _ => by
    rw [← Real.exp_add]
    congr 1
    ring

/-- The exponential rule with `β ≥ 0` meets (D6).

* `A`: the actions
* `β`: the parameter
* `hβ`: `β` is not negative

The result is `AxiomD6 costs id (expRule β)`. -/
theorem expRule_axiomD6 {β : ℝ} (hβ : 0 ≤ β) : AxiomD6 costs id (expRule β : DecisionRule ℝ A) :=
  luceRule_axiomD6 (fun _ _ => Real.exp_pos _) fun _ _ _ _ hyz =>
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hyz hβ))

/-- The exponential rule with `β > 0` meets the strict (D6).

* `A`: the actions
* `β`: the parameter
* `hβ`: `β` is positive

The result is `AxiomD6Strict costs id (expRule β)`. -/
theorem expRule_axiomD6Strict {β : ℝ} (hβ : 0 < β) :
    AxiomD6Strict costs id (expRule β : DecisionRule ℝ A) :=
  luceRule_axiomD6Strict (fun _ _ => Real.exp_pos _) fun _ _ _ _ hyz =>
    Real.exp_lt_exp.2 (neg_lt_neg (mul_lt_mul_of_pos_left hyz hβ))

/-- The strict (D6) gives (D6) for a rule on costs with (D2), (D3) and (D4): equal costs get equal
probabilities by (D2).

* `A`: the actions
* `r`: the rule
* `hA`: there are three different actions
* `hr`: `r` obeys the laws of a decision rule
* `h2`, `h3`, `h4`: (D2), (D3), (D4)
* `h6`: the strict (D6)

The result is `AxiomD6 costs id r`. -/
theorem axiomD6_of_strict (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) {r : DecisionRule ℝ A}
    (hr : r.IsRule) (h2 : AxiomD2 costs r) (h3 : AxiomD3 costs r) (h4 : AxiomD4 costs r)
    (h6 : AxiomD6Strict costs id r) : AxiomD6 costs id r := by
  obtain ⟨v, hv, hs⟩ := luceForm_of_axioms hA (hr.isRuleOn costs) h2 h3 h4
  obtain ⟨a, b, -, hab, -, -⟩ := hA
  refine hs.symm.axiomD6 (luceRule_axiomD6 hv fun y hy z hz hyz => ?_)
  rcases eq_or_lt_of_le hyz with h | h
  · have h' : y = z := h
    rw [h']
  · exact (luceRule_weight_lt ⟨a, b, hab⟩ hv (hs.axiomD6Strict h6) hy hz h).le

/-! ### (T2): the power law -/

/-- **(T2), from the axioms to the form**: with at least three actions, a rule on costs that meets
(D2) to (D5) and (D6) is a power law with an exponent that is not negative.

* `A`: the actions
* `r`: the rule
* `hA`: there are three different actions
* `hr`: `r` obeys the laws of a decision rule
* `h2`, `h3`, `h4`, `h5`, `h6`: (D2), (D3), (D4), (D5), (D6)

The result: some `β ≥ 0` such that `r` is the same as `powerLaw β` on costs. -/
theorem powerForm_of_axioms (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) {r : DecisionRule ℝ A}
    (hr : r.IsRule) (h2 : AxiomD2 costs r) (h3 : AxiomD3 costs r) (h4 : AxiomD4 costs r)
    (h5 : AxiomD5 r) (h6 : AxiomD6 costs id r) :
    ∃ β : ℝ, 0 ≤ β ∧ SameOn costs r (powerLaw β) := by
  obtain ⟨v, hv, hs⟩ := luceForm_of_axioms hA (hr.isRuleOn costs) h2 h3 h4
  obtain ⟨a, b, -, hab, -, -⟩ := hA
  obtain ⟨β, k, hβ, hk, h⟩ := scaleRatio_rpow (v := v) (fun c hc => hv c hc)
    (fun x y hx hxy =>
      luceRule_weight_le ⟨a, b, hab⟩ hv (hs.axiomD6 h6) hx (lt_of_lt_of_le hx hxy) hxy)
    (fun x y k hx hy hk => luceRule_ratio_of_invariant ⟨a, b, hab⟩ hv
      (hs.invariantUnder (h5 k hk)) hx hy (mul_pos hk hx) (mul_pos hk hy))
  exact ⟨β, hβ, hs.trans (luceRule_sameOn_of_mul hk.ne' fun c hc => by
    rw [h c hc, powerWeight_of_pos β hc])⟩

/-- **(T2)**: with at least three actions, the decision rules on costs that meet (D2) to (D5) and
(D6) are exactly the power laws `π(a) ∝ c(a)^(−β)` with `β ≥ 0`.

* `A`: the actions
* `r`: the rule
* `hA`: there are three different actions
* `hr`: `r` obeys the laws of a decision rule

The result is the equivalence. -/
theorem powerForm_iff (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) {r : DecisionRule ℝ A}
    (hr : r.IsRule) :
    (AxiomD2 costs r ∧ AxiomD3 costs r ∧ AxiomD4 costs r ∧ AxiomD5 r ∧ AxiomD6 costs id r) ↔
      ∃ β : ℝ, 0 ≤ β ∧ SameOn costs r (powerLaw β) := by
  constructor
  · rintro ⟨h2, h3, h4, h5, h6⟩
    exact powerForm_of_axioms hA hr h2 h3 h4 h5 h6
  · rintro ⟨β, hβ, hs⟩
    exact ⟨hs.symm.axiomD2 (luceRule_axiomD2 _ _),
      hs.symm.axiomD3 (luceRule_axiomD3 fun c _ => powerWeight_pos β c),
      hs.symm.axiomD4 (luceRule_axiomD4 _ _),
      fun k hk => hs.symm.invariantUnder (powerLaw_axiomD5 β k hk),
      hs.symm.axiomD6 (powerLaw_axiomD6 hβ)⟩

/-- **(T2), strict**: with the strict (D6) the exponent is positive, and conversely.

* `A`: the actions
* `r`: the rule
* `hA`: there are three different actions
* `hr`: `r` obeys the laws of a decision rule

The result is the equivalence. -/
theorem powerForm_strict_iff (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) {r : DecisionRule ℝ A}
    (hr : r.IsRule) :
    (AxiomD2 costs r ∧ AxiomD3 costs r ∧ AxiomD4 costs r ∧ AxiomD5 r ∧
        AxiomD6Strict costs id r) ↔
      ∃ β : ℝ, 0 < β ∧ SameOn costs r (powerLaw β) := by
  constructor
  · rintro ⟨h2, h3, h4, h5, h6⟩
    obtain ⟨β, hβ, hs⟩ := powerForm_of_axioms hA hr h2 h3 h4 h5
      (axiomD6_of_strict hA hr h2 h3 h4 h6)
    refine ⟨β, lt_of_le_of_ne hβ fun h0 => ?_, hs⟩
    obtain ⟨a, b, -, hab, -, -⟩ := hA
    have h := luceRule_weight_lt ⟨a, b, hab⟩ (fun c _ => powerWeight_pos β c)
      (hs.axiomD6Strict h6) (Set.mem_Ioi.2 one_pos) (Set.mem_Ioi.2 two_pos) one_lt_two
    rw [powerWeight_of_pos β one_pos, powerWeight_of_pos β two_pos, ← h0] at h
    simp at h
  · rintro ⟨β, hβ, hs⟩
    obtain ⟨h2, h3, h4, h5, -⟩ := (powerForm_iff hA hr).2 ⟨β, hβ.le, hs⟩
    exact ⟨h2, h3, h4, h5, hs.symm.axiomD6Strict (powerLaw_axiomD6Strict hβ)⟩

/-- The exponent of a power law is determined by the rule, for at least two actions.

* `A`: the actions
* `hA`: there are two different actions
* `β`, `β'`: two exponents
* `h`: their power laws are the same on costs

The result is `β = β'`. -/
theorem powerLaw_unique (hA : ∃ a b : A, a ≠ b) {β β' : ℝ}
    (h : SameOn costs (powerLaw β : DecisionRule ℝ A) (powerLaw β')) : β = β' := by
  obtain ⟨k, -, hkv⟩ := luceRule_unique hA (fun c _ => powerWeight_pos β c)
    (fun c _ => powerWeight_pos β' c) h
  have h1 := hkv 1 (Set.mem_Ioi.2 one_pos)
  have h2 := hkv 2 (Set.mem_Ioi.2 two_pos)
  rw [powerWeight_of_pos _ one_pos, powerWeight_of_pos _ one_pos, Real.one_rpow, Real.one_rpow,
    mul_one] at h1
  rw [powerWeight_of_pos _ two_pos, powerWeight_of_pos _ two_pos, ← h1, one_mul] at h2
  exact (neg_injective ((Real.rpow_right_inj two_pos (by norm_num)).1 h2)).symm

/-! ### (T3): the exponential rule -/

/-- **(T3), from the axioms to the form**: with at least three actions, a rule on costs that meets
(D2) to (D4), (D5′) and (D6) is an exponential rule with a parameter that is not negative.

* `A`: the actions
* `r`: the rule
* `hA`: there are three different actions
* `hr`: `r` obeys the laws of a decision rule
* `h2`, `h3`, `h4`, `h5`, `h6`: (D2), (D3), (D4), (D5′), (D6)

The result: some `β ≥ 0` such that `r` is the same as `expRule β` on costs. -/
theorem expForm_of_axioms (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) {r : DecisionRule ℝ A}
    (hr : r.IsRule) (h2 : AxiomD2 costs r) (h3 : AxiomD3 costs r) (h4 : AxiomD4 costs r)
    (h5 : AxiomD5Shift r) (h6 : AxiomD6 costs id r) :
    ∃ β : ℝ, 0 ≤ β ∧ SameOn costs r (expRule β) := by
  obtain ⟨v, hv, hs⟩ := luceForm_of_axioms hA (hr.isRuleOn costs) h2 h3 h4
  obtain ⟨a, b, -, hab, -, -⟩ := hA
  have hD : ∀ x ∈ costs, ∀ t : ℝ, 0 ≤ t → x + t ∈ costs := fun x hx t ht =>
    Set.mem_Ioi.2 (add_pos_of_pos_of_nonneg (Set.mem_Ioi.1 hx) ht)
  obtain ⟨β, k, hβ, hk, h⟩ := shiftRatio_exp hD hv
    (fun x hx y hy hxy => luceRule_weight_le ⟨a, b, hab⟩ hv (hs.axiomD6 h6) hx hy hxy)
    (fun x hx y hy t ht => luceRule_ratio_of_invariant ⟨a, b, hab⟩ hv
      (hs.invariantUnder (h5 t)) hx hy (hD x hx t ht) (hD y hy t ht))
    (x₀ := 1) (Set.mem_Ioi.2 one_pos)
  exact ⟨β, hβ, hs.trans (luceRule_sameOn_of_mul hk.ne' h)⟩

/-- **(T3)**: with at least three actions, the decision rules on costs that meet (D2) to (D4),
(D5′) and (D6) are exactly the exponential rules `π(a) ∝ e^(−β c(a))` with `β ≥ 0`.

* `A`: the actions
* `r`: the rule
* `hA`: there are three different actions
* `hr`: `r` obeys the laws of a decision rule

The result is the equivalence. -/
theorem expForm_iff (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) {r : DecisionRule ℝ A}
    (hr : r.IsRule) :
    (AxiomD2 costs r ∧ AxiomD3 costs r ∧ AxiomD4 costs r ∧ AxiomD5Shift r ∧
        AxiomD6 costs id r) ↔
      ∃ β : ℝ, 0 ≤ β ∧ SameOn costs r (expRule β) := by
  constructor
  · rintro ⟨h2, h3, h4, h5, h6⟩
    exact expForm_of_axioms hA hr h2 h3 h4 h5 h6
  · rintro ⟨β, hβ, hs⟩
    exact ⟨hs.symm.axiomD2 (luceRule_axiomD2 _ _),
      hs.symm.axiomD3 (luceRule_axiomD3 fun _ _ => Real.exp_pos _),
      hs.symm.axiomD4 (luceRule_axiomD4 _ _),
      fun t => hs.symm.invariantUnder (expRule_axiomD5Shift β t),
      hs.symm.axiomD6 (expRule_axiomD6 hβ)⟩

/-- **(T3), strict**: with the strict (D6) the parameter is positive, and conversely.

* `A`: the actions
* `r`: the rule
* `hA`: there are three different actions
* `hr`: `r` obeys the laws of a decision rule

The result is the equivalence. -/
theorem expForm_strict_iff (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) {r : DecisionRule ℝ A}
    (hr : r.IsRule) :
    (AxiomD2 costs r ∧ AxiomD3 costs r ∧ AxiomD4 costs r ∧ AxiomD5Shift r ∧
        AxiomD6Strict costs id r) ↔
      ∃ β : ℝ, 0 < β ∧ SameOn costs r (expRule β) := by
  constructor
  · rintro ⟨h2, h3, h4, h5, h6⟩
    obtain ⟨β, hβ, hs⟩ := expForm_of_axioms hA hr h2 h3 h4 h5
      (axiomD6_of_strict hA hr h2 h3 h4 h6)
    refine ⟨β, lt_of_le_of_ne hβ fun h0 => ?_, hs⟩
    obtain ⟨a, b, -, hab, -, -⟩ := hA
    have h := luceRule_weight_lt ⟨a, b, hab⟩ (fun _ _ => Real.exp_pos _)
      (hs.axiomD6Strict h6) (Set.mem_Ioi.2 one_pos) (Set.mem_Ioi.2 two_pos) one_lt_two
    rw [← h0] at h
    simp at h
  · rintro ⟨β, hβ, hs⟩
    obtain ⟨h2, h3, h4, h5, -⟩ := (expForm_iff hA hr).2 ⟨β, hβ.le, hs⟩
    exact ⟨h2, h3, h4, h5, hs.symm.axiomD6Strict (expRule_axiomD6Strict hβ)⟩

/-- The parameter of an exponential rule is determined by the rule, for at least two actions.

* `A`: the actions
* `hA`: there are two different actions
* `β`, `β'`: two parameters
* `h`: their exponential rules are the same on costs

The result is `β = β'`. -/
theorem expRule_unique (hA : ∃ a b : A, a ≠ b) {β β' : ℝ}
    (h : SameOn costs (expRule β : DecisionRule ℝ A) (expRule β')) : β = β' := by
  obtain ⟨k, hk, hkv⟩ := luceRule_unique hA (fun _ _ => Real.exp_pos _)
    (fun _ _ => Real.exp_pos _) h
  have h1 := congrArg Real.log (hkv 1 (Set.mem_Ioi.2 one_pos))
  have h2 := congrArg Real.log (hkv 2 (Set.mem_Ioi.2 two_pos))
  rw [Real.log_mul hk.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at h1 h2
  linarith

/-! ### (T4): the uniform rule -/

/-- The uniform rule is the Luce rule with constant weights.

* `A`: the actions

The result: `luceRule (fun _ => 1)` and `uniformRule` are the same on costs. -/
theorem luceRule_one_sameOn_uniformRule :
    SameOn costs (luceRule fun _ => 1 : DecisionRule ℝ A) uniformRule := by
  intro l c hm a ha
  rw [actProb_luceRule _ hm.nodup c ha, actProb_uniformRule hm.nodup c ha, List.map_const',
    List.sum_replicate, nsmul_eq_mul, mul_one]

/-- **(T4)**: with at least three actions, the uniform rule is the only decision rule on costs
that meets (D2) to (D4) and both (D5) and (D5′). Neither (D6) nor any regularity is needed.

* `A`: the actions
* `r`: the rule
* `hA`: there are three different actions
* `hr`: `r` obeys the laws of a decision rule

The result is the equivalence. -/
theorem uniformForm_iff (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) {r : DecisionRule ℝ A}
    (hr : r.IsRule) :
    (AxiomD2 costs r ∧ AxiomD3 costs r ∧ AxiomD4 costs r ∧ AxiomD5 r ∧ AxiomD5Shift r) ↔
      SameOn costs r uniformRule := by
  constructor
  · rintro ⟨h2, h3, h4, h5, h5'⟩
    obtain ⟨v, hv, hs⟩ := luceForm_of_axioms hA (hr.isRuleOn costs) h2 h3 h4
    obtain ⟨a, b, -, hab, -, -⟩ := hA
    have hc := scaleShift_const (v := v) (fun c hc => hv c hc)
      (fun x y k hx hy hk => luceRule_ratio_of_invariant ⟨a, b, hab⟩ hv
        (hs.invariantUnder (h5 k hk)) hx hy (mul_pos hk hx) (mul_pos hk hy))
      (fun x y t hx hy ht => luceRule_ratio_of_invariant ⟨a, b, hab⟩ hv
        (hs.invariantUnder (h5' t)) hx hy (add_pos hx ht) (add_pos hy ht))
    refine (hs.trans (luceRule_sameOn_of_mul (k := v 1) (hv 1 (Set.mem_Ioi.2 one_pos)).ne'
      fun c hc' => ?_)).trans luceRule_one_sameOn_uniformRule
    rw [mul_one]
    exact hc c hc'
  · intro hs
    have hs' := luceRule_one_sameOn_uniformRule.trans hs.symm
    exact ⟨hs'.axiomD2 (luceRule_axiomD2 _ _),
      hs'.axiomD3 (luceRule_axiomD3 fun _ _ => one_pos), hs'.axiomD4 (luceRule_axiomD4 _ _),
      fun _ _ => hs.symm.invariantUnder fun _ _ _ _ _ _ => rfl,
      fun _ => hs.symm.invariantUnder fun _ _ _ _ _ _ => rfl⟩

/-! ### (D7): families of rules -/

/-- The power laws with the exponents `k β` form a family with (D7).

* `A`: the actions
* `k`: the constant

The result is `AxiomD7 fun β => powerLaw (k * β)`. -/
theorem powerLaw_axiomD7 (k : ℝ) : AxiomD7 fun β => (powerLaw (k * β) : DecisionRule ℝ A) := by
  intro β t hβ ht l c hm a ha
  have hm' : IsMenu costs l fun b => c b ^ t :=
    ⟨hm.ne_nil, hm.nodup, fun b hb => Real.rpow_pos_of_pos (hm.mem b hb) t⟩
  have hp : ∀ b ∈ l, (c b ^ t) ^ (-(k * (β / t))) = c b ^ (-(k * β)) := fun b hb => by
    rw [← Real.rpow_mul (le_of_lt (hm.mem b hb))]
    congr 1
    field_simp
  rw [actProb_powerLaw _ hm' ha, actProb_powerLaw _ hm ha, hp a ha, List.map_congr_left hp]

/-- **(D7) fixes the family up to the unit of `β`**: with at least three actions, a family of
rules with (D7) whose rule at `β = 1` meets (D2) to (D5) and (D6) is the family of the power laws
with the exponents `k β`, for one constant `k ≥ 0`. With `β = β_r`, form (c) of question B2 is
`k = 1` and form (b) is `k = 1/(ηρ)`.

* `A`: the actions
* `r`: the family of rules
* `hA`: there are three different actions
* `hr`: the rule at `β = 1` obeys the laws of a decision rule
* `h2`, `h3`, `h4`, `h5`, `h6`: (D2) to (D5) and (D6) for the rule at `β = 1`
* `h7`: (D7) for the family

The result: some `k ≥ 0` such that `r β` is the same as `powerLaw (k * β)` for all `β > 0`. -/
theorem powerForm_family (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) {r : ℝ → DecisionRule ℝ A}
    (hr : (r 1).IsRule) (h2 : AxiomD2 costs (r 1)) (h3 : AxiomD3 costs (r 1))
    (h4 : AxiomD4 costs (r 1)) (h5 : AxiomD5 (r 1)) (h6 : AxiomD6 costs id (r 1))
    (h7 : AxiomD7 r) :
    ∃ k : ℝ, 0 ≤ k ∧ ∀ β, 0 < β → SameOn costs (r β) (powerLaw (k * β)) := by
  obtain ⟨k, hk, h⟩ := powerForm_of_axioms hA hr h2 h3 h4 h5 h6
  refine ⟨k, hk, fun β hβ l c hm a ha => ?_⟩
  have hm' : IsMenu costs l fun b => c b ^ β :=
    ⟨hm.ne_nil, hm.nodup, fun b hb => Real.rpow_pos_of_pos (hm.mem b hb) β⟩
  have e := h7 β β hβ hβ l c hm a ha
  rw [div_self hβ.ne', h l _ hm' a ha] at e
  have e' := powerLaw_axiomD7 (A := A) k β β hβ hβ l c hm a ha
  simp only [div_self hβ.ne', mul_one] at e'
  rw [← e, e']

end SafeAgents

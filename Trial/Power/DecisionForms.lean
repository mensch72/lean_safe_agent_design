import Trial.Power.DecisionAxioms

/-!
# The Luce forms of a decision rule, and Luce's theorem (trial; plan task 3.2, question B2)

The forms of ruling 71 on rules that read one datum per action, and the first theorem on them,
with the axioms of `Trial/Power/DecisionAxioms.lean`. "Has the form F" is `SameOn`: the same
probabilities at every menu with admissible data.

* **The forms** (for review): `luceRule v`, `π(a) = v(x_a) / Σ_b v(x_b)`; on costs `powerLaw β`,
  `v(c) = c^(−β)`; `expRule β`, `v(c) = e^(−βc)`; `uniformRule`; their laws and probabilities.
* **(T1)** `luceForm_iff`, for at least three actions: (D2), (D3) and (D4) hold exactly for the
  Luce forms with a positive weight function `v`. The datum may be of any type; on costs (D1) is
  built into the type of the rule. For two actions (D4) says nothing and the theorem fails
  (`Trial/Power/DecisionVerdictsTwo.lean`).

The uniqueness of `v` and the characterisations on costs, (T2) to (T4), are in
`Trial/Power/DecisionFormsCost.lean`; the forms (a) to (c) of question B2 as rules on laws of `L`
are in `Trial/Power/DecisionFormsLaw.lean`.

**Status**: every theorem is proved in Lean, with the standard axioms only; no `sorry`.
-/

namespace SafeAgents

variable {V A : Type}

/-! ### The forms -/

/-- The **Luce rule** with the weight function `v`: the probability of an available action is the
weight of its datum divided by the sum of the weights over the menu,
`π(a) = v(x a) / Σ_{b ∈ l} v(x b)`.

* `V`, `A`: the data and the actions
* `v`: the weight of a datum

The result is the rule; it is a probability where the weights are positive. -/
noncomputable def luceRule (v : V → ℝ) : DataRule V A := fun l x =>
  FinDist.ofFn l fun a => v (x a) / (l.map fun b => v (x b)).sum

/-- The weight of a cost under the power law: `c^(−β)` for a positive cost. For a number that is
not a cost (`c ≤ 0`) the weight is 1; this convention only makes the rule a probability for all
real data, as the laws `DecisionRule.IsRule` ask.

* `β`: the exponent
* `c`: the cost

The result is a positive real. -/
noncomputable def powerWeight (β c : ℝ) : ℝ := if 0 < c then c ^ (-β) else 1

/-- The **power law** with the exponent `β`: `π(a) ∝ c(a)^(−β)`. With `c(a) = E[2^(−ηρ L)]` and
`Q(a) = −log₂ c(a) / (ηρ)` it is `π(a) ∝ 2^(ηρβ Q(a))`: form (c) of question B2 with `β = β_r`,
and form (b) with `β = β_r/(ηρ)`.

* `A`: the actions
* `β`: the exponent

The result is the rule on costs. -/
noncomputable def powerLaw (β : ℝ) : DecisionRule ℝ A := luceRule (powerWeight β)

/-- The **exponential rule** with the parameter `β`: `π(a) ∝ e^(−β c(a))`, the Boltzmann rule on
the costs themselves and not on their logarithms.

* `A`: the actions
* `β`: the parameter

The result is the rule on costs. -/
noncomputable def expRule (β : ℝ) : DecisionRule ℝ A := luceRule fun c => Real.exp (-(β * c))

/-- The **uniform rule**: every available action gets the same probability, whatever the costs.

* `A`: the actions

The result is the rule on costs. -/
noncomputable def uniformRule : DecisionRule ℝ A := fun l _ => uniformTie l

/-! ### Probabilities and laws of the forms -/

/-- The probability of an available action under a Luce rule.

* `V`, `A`: the data and the actions
* `v`: the weight function
* `l`: the available actions
* `hl`: `l` lists no action twice
* `x`: the data
* `a`: an action
* `ha`: `a` is available

The result is `v (x a) / Σ_{b ∈ l} v (x b)`. -/
theorem actProb_luceRule (v : V → ℝ) {l : List A} (hl : l.Nodup) (x : A → V) {a : A}
    (ha : a ∈ l) : actProb (luceRule v) l x a = v (x a) / (l.map fun b => v (x b)).sum :=
  FinDist.toFinsupp_ofFn hl _ ha

/-- The probability of an available action under the uniform rule.

* `A`: the actions
* `l`: the available actions
* `hl`: `l` lists no action twice
* `c`: the costs
* `a`: an action
* `ha`: `a` is available

The result is one over the number of the available actions. -/
theorem actProb_uniformRule {l : List A} (hl : l.Nodup) (c : A → ℝ) {a : A} (ha : a ∈ l) :
    actProb uniformRule l c a = 1 / (l.length : ℝ) :=
  FinDist.toFinsupp_ofFn hl (fun _ => 1 / (l.length : ℝ)) ha

/-- A Luce rule with positive weights is a probability on a list that is not empty.

* `V`, `A`: the data and the actions
* `v`: the weight function
* `l`: the available actions
* `x`: the data
* `hl`: `l` is not empty
* `hv`: the weights of the data on `l` are positive

The result is `(luceRule v l x).IsProb`. -/
theorem luceRule_isProb {v : V → ℝ} {l : List A} {x : A → V} (hl : l ≠ [])
    (hv : ∀ a ∈ l, 0 < v (x a)) : (luceRule v l x).IsProb := by
  have hpos : 0 < (l.map fun b => v (x b)).sum := sum_map_pos_of_pos hl hv
  refine ⟨fun p hp => ?_, ?_⟩
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hp
    exact div_nonneg (hv a ha).le hpos.le
  · show ((l.map fun a => (a, v (x a) / (l.map fun b => v (x b)).sum)).map Prod.snd).sum = 1
    rw [List.map_map]
    show (l.map fun a => v (x a) / (l.map fun b => v (x b)).sum).sum = 1
    simp only [div_eq_mul_inv]
    rw [List.sum_map_mul_right, mul_inv_cancel₀ hpos.ne']

/-- A Luce rule charges available actions only.

* `V`, `A`: the data and the actions
* `v`: the weight function
* `l`, `x`: the available actions and the data
* `a`: the action
* `h`: the rule charges `a`

The result is `a ∈ l`. -/
theorem luceRule_charges {v : V → ℝ} {l : List A} {x : A → V} {a : A}
    (h : (luceRule v l x).Charges a) : a ∈ l := by
  obtain ⟨w, hw, -⟩ := h
  obtain ⟨b, hb, hbe⟩ := List.mem_map.1 hw
  exact (Prod.mk.inj hbe).1 ▸ hb

/-- A Luce rule reads the data of the available actions only.

* `V`, `A`: the data and the actions
* `v`: the weight function
* `l`: the available actions
* `x`, `x'`: two assignments of data
* `h`: they agree on `l`

The result is `luceRule v l x = luceRule v l x'`. -/
theorem luceRule_reads (v : V → ℝ) {l : List A} {x x' : A → V} (h : ∀ a ∈ l, x a = x' a) :
    luceRule v l x = luceRule v l x' := by
  have hs : (l.map fun b => v (x b)) = l.map fun b => v (x' b) :=
    List.map_congr_left fun b hb => by rw [h b hb]
  exact congrArg FinDist.mk (List.map_congr_left fun a ha => by simp only [h a ha, hs])

/-- A Luce rule whose weights are positive on the admissible data obeys the laws there.

* `V`, `A`: the data and the actions
* `D`: the admissible data
* `v`: the weight function
* `hv`: `v` is positive on `D`

The result is `DataRule.IsRuleOn D (luceRule v)`. -/
theorem luceRule_isRuleOn {D : Set V} {v : V → ℝ} (hv : ∀ y ∈ D, 0 < v y) :
    DataRule.IsRuleOn D (luceRule v : DataRule V A) where
  onList _ _ _ _ h := luceRule_charges h
  reads _ _ _ _ h := luceRule_reads v h
  prob _ _ hm := luceRule_isProb hm.ne_nil fun a ha => hv _ (hm.mem a ha)

/-- A Luce rule on costs whose weights are positive everywhere obeys the laws of a decision rule.

* `A`: the actions
* `v`: the weight function
* `hv`: `v` is positive

The result is `(luceRule v).IsRule`. -/
theorem luceRule_isRule {v : ℝ → ℝ} (hv : ∀ c, 0 < v c) :
    DecisionRule.IsRule (luceRule v : DecisionRule ℝ A) where
  onList _ _ _ h := luceRule_charges h
  reads _ _ _ h := luceRule_reads v h
  prob _ _ hl := luceRule_isProb hl fun _ _ => hv _

/-- The weights of the power law are positive.

* `β`: the exponent
* `c`: a real

The result is `0 < powerWeight β c`. -/
theorem powerWeight_pos (β c : ℝ) : 0 < powerWeight β c := by
  unfold powerWeight
  split_ifs with h
  · exact Real.rpow_pos_of_pos h _
  · exact one_pos

/-- The weight of a cost under the power law.

* `β`: the exponent
* `c`: the cost
* `hc`: `c` is positive

The result is `powerWeight β c = c ^ (−β)`. -/
theorem powerWeight_of_pos (β : ℝ) {c : ℝ} (hc : 0 < c) : powerWeight β c = c ^ (-β) :=
  ite_eq_left hc

/-- **The power law at a menu of costs**.

* `A`: the actions
* `β`: the exponent
* `l`, `c`: the menu and the costs
* `hm`: they form a menu with positive costs
* `a`: an action
* `ha`: `a` is available

The result is `c(a)^(−β) / Σ_{b ∈ l} c(b)^(−β)`. -/
theorem actProb_powerLaw (β : ℝ) {l : List A} {c : A → ℝ} (hm : IsMenu costs l c) {a : A}
    (ha : a ∈ l) :
    actProb (powerLaw β) l c a = c a ^ (-β) / (l.map fun b => c b ^ (-β)).sum := by
  rw [powerLaw, actProb_luceRule _ hm.nodup c ha, powerWeight_of_pos β (hm.mem a ha),
    List.map_congr_left fun b hb => powerWeight_of_pos β (hm.mem b hb)]

/-- The power law obeys the laws of a decision rule.

* `A`: the actions
* `β`: the exponent

The result is `(powerLaw β).IsRule`. -/
theorem powerLaw_isRule (β : ℝ) : DecisionRule.IsRule (powerLaw β : DecisionRule ℝ A) :=
  luceRule_isRule (powerWeight_pos β)

/-- The exponential rule obeys the laws of a decision rule.

* `A`: the actions
* `β`: the parameter

The result is `(expRule β).IsRule`. -/
theorem expRule_isRule (β : ℝ) : DecisionRule.IsRule (expRule β : DecisionRule ℝ A) :=
  luceRule_isRule fun _ => Real.exp_pos _

/-- The uniform rule obeys the laws of a decision rule.

* `A`: the actions

The result is `uniformRule.IsRule`. -/
theorem uniformRule_isRule : DecisionRule.IsRule (uniformRule : DecisionRule ℝ A) where
  onList l _ a h := uniformTie_isTie.onList l a h
  reads _ _ _ _ := rfl
  prob l _ hl := uniformTie_isTie.prob l hl

/-! ### Menus of two actions, and a third action -/

/-- Two different actions with admissible data form a menu.

* `V`, `A`: the data and the actions
* `D`: the admissible data
* `a`, `b`: the two actions
* `hab`: they differ
* `x`: the data
* `ha`, `hb`: the data of `a` and `b` are admissible

The result is `IsMenu D [a, b] x`. -/
theorem isMenu_pair {D : Set V} {a b : A} (hab : a ≠ b) {x : A → V} (ha : x a ∈ D)
    (hb : x b ∈ D) : IsMenu D [a, b] x where
  ne_nil := List.cons_ne_nil _ _
  nodup := by simp [hab]
  mem := by simp [ha, hb]

/-- Among at least three actions there is one that differs from two given ones.

* `A`: the actions
* `hA`: there are three different actions
* `a`, `b`: two actions

The result is an action `z` with `z ≠ a` and `z ≠ b`. -/
theorem exists_third_action (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) (a b : A) :
    ∃ z, z ≠ a ∧ z ≠ b := by
  obtain ⟨a₁, a₂, a₃, h12, h13, h23⟩ := hA
  by_contra hne
  have h : ∀ z, z = a ∨ z = b := fun z => by
    by_contra hz
    exact hne ⟨z, fun h => hz (Or.inl h), fun h => hz (Or.inr h)⟩
  rcases h a₁ with h1 | h1 <;> rcases h a₂ with h2 | h2 <;> rcases h a₃ with h3 | h3 <;>
    first
      | exact h12 (h1.trans h2.symm)
      | exact h13 (h1.trans h3.symm)
      | exact h23 (h2.trans h3.symm)

/-- Under (D2) two pairs of actions with the same data get the same probabilities.

* `V`, `A`: the data and the actions
* `D`: the admissible data
* `R`: the rule
* `h2`: (D2)
* `a`, `b`: the first pair
* `a'`, `b'`: the second pair
* `hab`, `hab'`: the actions of each pair differ
* `x`, `x'`: the data at the first and at the second pair
* `ha`, `hb`: the data of `a` and `b` are admissible
* `hxa`, `hxb`: `a'` has the datum of `a`, and `b'` that of `b`

The result: `a'` has the probability of `a`, and `b'` that of `b`. -/
theorem AxiomD2.pair {D : Set V} {R : DataRule V A} (h2 : AxiomD2 D R) {a b a' b' : A}
    (hab : a ≠ b) (hab' : a' ≠ b') {x x' : A → V} (ha : x a ∈ D) (hb : x b ∈ D)
    (hxa : x' a' = x a) (hxb : x' b' = x b) :
    actProb R [a', b'] x' a' = actProb R [a, b] x a ∧
      actProb R [a', b'] x' b' = actProb R [a, b] x b := by
  classical
  obtain ⟨σ, hσa, hσb⟩ : ∃ σ : A → A, σ a = a' ∧ σ b = b' :=
    ⟨fun c => if c = a then a' else b', by simp, by simp [hab.symm]⟩
  have hl : [a', b'] = [a, b].map σ := by simp [hσa, hσb]
  have key := h2 σ [a, b] [a', b'] x x' (isMenu_pair hab ha hb)
    (isMenu_pair hab' (by rw [hxa]; exact ha) (by rw [hxb]; exact hb)) (List.Perm.of_eq hl)
    (fun c hc => by
      rcases List.mem_pair.1 hc with h | h
      · rw [h, hσa, hxa]
      · rw [h, hσb, hxb])
  have h1 := key a (List.mem_pair.2 (Or.inl rfl))
  have h1' := key b (List.mem_pair.2 (Or.inr rfl))
  rw [hσa] at h1
  rw [hσb] at h1'
  exact ⟨h1, h1'⟩

/-! ### Luce's theorem (T1) -/

/-- **(T1), from the axioms to the form**: with at least three actions, a rule that meets (D2),
(D3) and (D4) on admissible data is a Luce rule there, with positive weights. The weight of a
datum `y` is the ratio of the probabilities of two actions with the data `y` and `y₀`, for a fixed
`y₀`; a third action with the datum `y₀` compares any two actions.

* `V`, `A`: the data and the actions
* `D`: the admissible data
* `R`: the rule
* `hA`: there are three different actions
* `hR`: `R` obeys the laws of a rule on `D`
* `h2`, `h3`, `h4`: (D2), (D3), (D4)

The result: some `v`, positive on `D`, such that `R` is the same as `luceRule v` on `D`. -/
theorem luceForm_of_axioms {D : Set V} {R : DataRule V A}
    (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) (hR : R.IsRuleOn D) (h2 : AxiomD2 D R)
    (h3 : AxiomD3 D R) (h4 : AxiomD4 D R) :
    ∃ v : V → ℝ, (∀ y ∈ D, 0 < v y) ∧ SameOn D R (luceRule v) := by
  classical
  rcases D.eq_empty_or_nonempty with hD | ⟨y₀, hy₀⟩
  · refine ⟨fun _ => 1, fun _ _ => one_pos, fun l x hm a ha => ?_⟩
    have := hm.mem a ha
    rw [hD] at this
    exact this.elim
  obtain ⟨a₁, a₂, -, h12, -, -⟩ := id hA
  obtain ⟨e, he₁, he₂⟩ : ∃ e : V → A → V, (∀ y, e y a₁ = y) ∧ ∀ y, e y a₂ = y₀ :=
    ⟨fun y c => if c = a₁ then y else y₀, fun y => by simp, fun y => by simp [h12.symm]⟩
  have hpm : ∀ y ∈ D, IsMenu D [a₁, a₂] (e y) := fun y hy =>
    isMenu_pair h12 (by rw [he₁]; exact hy) (by rw [he₂]; exact hy₀)
  obtain ⟨v, hvdef⟩ : ∃ v : V → ℝ, ∀ y,
      v y = actProb R [a₁, a₂] (e y) a₁ / actProb R [a₁, a₂] (e y) a₂ := ⟨_, fun _ => rfl⟩
  have hv : ∀ y ∈ D, 0 < v y := fun y hy => by
    rw [hvdef]
    exact div_pos (h3 _ _ (hpm y hy) _ (by simp)) (h3 _ _ (hpm y hy) _ (by simp))
  -- a pair whose second datum is the reference datum
  have href : ∀ (a z : A) (x : A → V), a ≠ z → x a ∈ D → x z = y₀ →
      actProb R [a, z] x a = v (x a) * actProb R [a, z] x z := by
    intro a z x haz hxa hxz
    obtain ⟨p1, p2⟩ := h2.pair h12 haz (x := e (x a)) (x' := x) (by rw [he₁]; exact hxa)
      (by rw [he₂]; exact hy₀) (he₁ _).symm (by rw [hxz, he₂])
    rw [p1, p2, hvdef]
    exact (div_mul_cancel₀ _ (h3 _ _ (hpm _ hxa) _ (by simp)).ne').symm
  -- the ratio in any pair
  have hpair : ∀ (a b : A) (x : A → V), a ≠ b → x a ∈ D → x b ∈ D →
      actProb R [a, b] x a * v (x b) = actProb R [a, b] x b * v (x a) := by
    intro a b x hab hxa hxb
    obtain ⟨z, hza, hzb⟩ := exists_third_action hA a b
    obtain ⟨x', ea, eb, ez⟩ : ∃ x' : A → V, x' a = x a ∧ x' b = x b ∧ x' z = y₀ :=
      ⟨Function.update x z y₀, Function.update_of_ne hza.symm _ _,
        Function.update_of_ne hzb.symm _ _, Function.update_self _ _ _⟩
    have ha' : x' a ∈ D := by rw [ea]; exact hxa
    have hb' : x' b ∈ D := by rw [eb]; exact hxb
    have hz' : x' z ∈ D := by rw [ez]; exact hy₀
    have m2 := isMenu_pair hab ha' hb'
    have maz := isMenu_pair hza.symm ha' hz'
    have mbz := isMenu_pair hzb.symm hb' hz'
    have m3 : IsMenu D [a, b, z] x' :=
      ⟨by simp, by simp [hab, hza.symm, hzb.symm], by simp [ha', hb', hz']⟩
    have r1 := h4 [a, b, z] [a, z] x' m3 maz a z (by simp) (by simp) (by simp) (by simp)
    have r2 := h4 [a, b, z] [b, z] x' m3 mbz b z (by simp) (by simp) (by simp) (by simp)
    have r3 := h4 [a, b, z] [a, b] x' m3 m2 a b (by simp) (by simp) (by simp) (by simp)
    rw [href a z x' hza.symm ha' ez] at r1
    rw [href b z x' hzb.symm hb' ez] at r2
    have q1 : actProb R [a, b, z] x' a = actProb R [a, b, z] x' z * v (x' a) :=
      mul_right_cancel₀ (h3 _ _ maz z (by simp)).ne' (by rw [r1]; ring)
    have q2 : actProb R [a, b, z] x' b = actProb R [a, b, z] x' z * v (x' b) :=
      mul_right_cancel₀ (h3 _ _ mbz z (by simp)).ne' (by rw [r2]; ring)
    rw [q1, q2] at r3
    have hxx : ∀ c ∈ [a, b], x c = x' c := fun c hc => by
      rcases List.mem_pair.1 hc with h | h
      · rw [h, ea]
      · rw [h, eb]
    have m := isMenu_pair hab hxa hxb
    rw [hR.actProb_congr m hxx a, hR.actProb_congr m hxx b, ← ea, ← eb]
    refine mul_left_cancel₀ (h3 _ _ m3 z (by simp)).ne' ?_
    linear_combination -r3
  refine ⟨v, hv, fun l x hm a ha => ?_⟩
  rw [actProb_luceRule v hm.nodup x ha]
  refine eq_div_sum_of_ratio (w := fun b => v (x b)) (fun b hb => hv _ (hm.mem b hb))
    (hR.sum_actProb hm) (fun b hb c hc => ?_) ha
  by_cases hbc : b = c
  · rw [hbc]
  · have hp := isMenu_pair hbc (hm.mem b hb) (hm.mem c hc)
    have r := h4 l [b, c] x hm hp b c hb hc (by simp) (by simp)
    have q := hpair b c x hbc (hm.mem b hb) (hm.mem c hc)
    refine mul_right_cancel₀ (h3 _ _ hp c (by simp)).ne' ?_
    linear_combination v (x c) * r + actProb R l x c * q

/-- A Luce rule meets (D2).

* `V`, `A`: the data and the actions
* `D`: the admissible data
* `v`: the weight function

The result is `AxiomD2 D (luceRule v)`. -/
theorem luceRule_axiomD2 (D : Set V) (v : V → ℝ) : AxiomD2 D (luceRule v : DataRule V A) := by
  intro σ l l' x x' hm hm' hp hx a ha
  rw [actProb_luceRule v hm'.nodup x' (hp.mem_iff.2 (List.mem_map_of_mem ha)),
    actProb_luceRule v hm.nodup x ha, hx a ha, (hp.map fun b => v (x' b)).sum_eq, List.map_map]
  exact congrArg (fun s => v (x a) / List.sum s)
    (List.map_congr_left fun b hb => congrArg v (hx b hb))

/-- A Luce rule with positive weights meets (D3).

* `V`, `A`: the data and the actions
* `D`: the admissible data
* `v`: the weight function
* `hv`: `v` is positive on `D`

The result is `AxiomD3 D (luceRule v)`. -/
theorem luceRule_axiomD3 {D : Set V} {v : V → ℝ} (hv : ∀ y ∈ D, 0 < v y) :
    AxiomD3 D (luceRule v : DataRule V A) := by
  intro l x hm a ha
  rw [actProb_luceRule v hm.nodup x ha]
  exact div_pos (hv _ (hm.mem a ha))
    (sum_map_pos_of_pos hm.ne_nil fun b hb => hv _ (hm.mem b hb))

/-- A Luce rule meets (D4).

* `V`, `A`: the data and the actions
* `D`: the admissible data
* `v`: the weight function

The result is `AxiomD4 D (luceRule v)`. -/
theorem luceRule_axiomD4 (D : Set V) (v : V → ℝ) : AxiomD4 D (luceRule v : DataRule V A) := by
  intro l l' x hm hm' a b ha hb ha' hb'
  rw [actProb_luceRule v hm.nodup x ha, actProb_luceRule v hm.nodup x hb,
    actProb_luceRule v hm'.nodup x ha', actProb_luceRule v hm'.nodup x hb']
  ring

/-! ### The axioms hold for a rule as for its form -/

/-- (D2) passes to a rule with the same probabilities.

* `V`, `A`: the data and the actions
* `D`: the admissible data
* `R`, `R'`: the two rules
* `h`: they are the same on `D`
* `h2`: (D2) for `R`

The result is (D2) for `R'`. -/
theorem SameOn.axiomD2 {D : Set V} {R R' : DataRule V A} (h : SameOn D R R')
    (h2 : AxiomD2 D R) : AxiomD2 D R' := by
  intro σ l l' x x' hm hm' hp hx a ha
  rw [← h l x hm a ha, ← h l' x' hm' _ (hp.mem_iff.2 (List.mem_map_of_mem ha))]
  exact h2 σ l l' x x' hm hm' hp hx a ha

/-- (D3) passes to a rule with the same probabilities.

* `V`, `A`, `D`, `R`, `R'`, `h`: as in `SameOn.axiomD2`
* `h3`: (D3) for `R`

The result is (D3) for `R'`. -/
theorem SameOn.axiomD3 {D : Set V} {R R' : DataRule V A} (h : SameOn D R R')
    (h3 : AxiomD3 D R) : AxiomD3 D R' := fun l x hm a ha => by
  rw [← h l x hm a ha]
  exact h3 l x hm a ha

/-- (D4) passes to a rule with the same probabilities.

* `V`, `A`, `D`, `R`, `R'`, `h`: as in `SameOn.axiomD2`
* `h4`: (D4) for `R`

The result is (D4) for `R'`. -/
theorem SameOn.axiomD4 {D : Set V} {R R' : DataRule V A} (h : SameOn D R R')
    (h4 : AxiomD4 D R) : AxiomD4 D R' := fun l l' x hm hm' a b ha hb ha' hb' => by
  rw [← h l x hm a ha, ← h l x hm b hb, ← h l' x hm' a ha', ← h l' x hm' b hb']
  exact h4 l l' x hm hm' a b ha hb ha' hb'

/-- Invariance under a transformation of the data passes to a rule with the same probabilities.

* `V`, `A`, `D`, `R`, `R'`, `h`: as in `SameOn.axiomD2`
* `T`: the transformation
* `hT`: `R` is invariant under `T`

The result is the invariance of `R'`. -/
theorem SameOn.invariantUnder {D : Set V} {R R' : DataRule V A} (h : SameOn D R R')
    {T : V → V} (hT : InvariantUnder D T R) : InvariantUnder D T R' := fun l x hm hm' a ha => by
  rw [← h l x hm a ha, ← h l _ hm' a ha]
  exact hT l x hm hm' a ha

/-- (D6) passes to a rule with the same probabilities.

* `V`, `A`, `D`, `R`, `R'`, `h`: as in `SameOn.axiomD2`
* `s`: the cost of a datum
* `h6`: (D6) for `R`

The result is (D6) for `R'`. -/
theorem SameOn.axiomD6 {D : Set V} {R R' : DataRule V A} (h : SameOn D R R') {s : V → ℝ}
    (h6 : AxiomD6 D s R) : AxiomD6 D s R' := fun l x hm a ha b hb hab => by
  rw [← h l x hm a ha, ← h l x hm b hb]
  exact h6 l x hm a ha b hb hab

/-- The strict (D6) passes to a rule with the same probabilities.

* `V`, `A`, `D`, `R`, `R'`, `h`: as in `SameOn.axiomD2`
* `s`: the cost of a datum
* `h6`: the strict (D6) for `R`

The result is the strict (D6) for `R'`. -/
theorem SameOn.axiomD6Strict {D : Set V} {R R' : DataRule V A} (h : SameOn D R R') {s : V → ℝ}
    (h6 : AxiomD6Strict D s R) : AxiomD6Strict D s R' := fun l x hm a ha b hb hab => by
  rw [← h l x hm a ha, ← h l x hm b hb]
  exact h6 l x hm a ha b hb hab

/-- **(T1)**: with at least three actions, the rules that meet (D2), (D3) and (D4) on admissible
data are exactly the Luce rules with positive weights.

* `V`, `A`: the data and the actions
* `D`: the admissible data
* `R`: the rule
* `hA`: there are three different actions
* `hR`: `R` obeys the laws of a rule on `D`

The result is the equivalence. -/
theorem luceForm_iff {D : Set V} {R : DataRule V A}
    (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) (hR : R.IsRuleOn D) :
    (AxiomD2 D R ∧ AxiomD3 D R ∧ AxiomD4 D R) ↔
      ∃ v : V → ℝ, (∀ y ∈ D, 0 < v y) ∧ SameOn D R (luceRule v) := by
  constructor
  · rintro ⟨h2, h3, h4⟩
    exact luceForm_of_axioms hA hR h2 h3 h4
  · rintro ⟨v, hv, hs⟩
    exact ⟨hs.symm.axiomD2 (luceRule_axiomD2 D v), hs.symm.axiomD3 (luceRule_axiomD3 hv),
      hs.symm.axiomD4 (luceRule_axiomD4 D v)⟩

end SafeAgents

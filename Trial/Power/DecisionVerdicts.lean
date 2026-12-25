import Trial.Power.DecisionFormsCost

/-!
# Which decision rule meets which axioms (trial; plan task 3.2, question B2)

The verdict table (T6) for the axioms of `Trial/Power/DecisionAxioms.lean`. Rows: the power law
`c^(−β)` and the exponential rule `e^(−βc)` with `β > 0`, the rule of least cost with uniform ties
(`leastRule uniformTie`, the case `β_r = ∞` of the paper's rule with the default tie rule of
amendment EM-6), the uniform rule (`β = 0`).

| rule | D1 | D2 | D3 | D4 | D5 | D5′ | D6 | D6 strict | D7 |
|---|---|---|---|---|---|---|---|---|---|
| power law | yes | yes | yes | yes | yes | no | yes | yes | yes |
| exponential | yes | yes | yes | yes | no | yes | yes | yes | no |
| least cost | yes | yes | no | yes | yes | yes | yes | no | yes |
| uniform | yes | yes | yes | yes | yes | yes | yes | no | yes |

* (D1) holds for every rule on costs (`decisionRule_axiomD1`). (D2) to (D4) for the first two
  rows are `luceRule_axiomD2`, `luceRule_axiomD3`, `luceRule_axiomD4`
  (`Trial/Power/DecisionForms.lean`); their other "yes" are in
  `Trial/Power/DecisionFormsCost.lean`.
* The "no" need two actions, and three for the least cost under the strict (D6): it gives the
  probability 0 to every action that is not best, so two such actions with different costs are
  tied. (D7) speaks of the family `β ↦ rule β`; the last two rows are constant families.
* The least cost meets (D4) in the multiplied form, although it is no Luce form with positive
  weights; it reads the order of the costs only (`leastRule_ordinal`), so it is invariant under
  every strictly increasing transformation of the costs.

**Status**: every verdict is proved in Lean, with the standard axioms only; no `sorry`.
-/

namespace SafeAgents

variable {A : Type}

/-! ### (D1), and the two Luce forms -/

/-- Every rule on costs meets (D1): it is given the costs only, and it reads those of the
available actions.

* `A`: the actions
* `r`: the rule
* `hr`: `r` obeys the laws of a decision rule

The result is `AxiomD1 costs id r`. -/
theorem decisionRule_axiomD1 {r : DecisionRule ℝ A} (hr : r.IsRule) : AxiomD1 costs id r :=
  fun _ _ _ hm _ h a _ => (hr.isRuleOn costs).actProb_congr hm h a

/-- The power law with an exponent that is not 0 does not meet (D5′), for at least two actions.

* `A`: the actions
* `hA`: there are two different actions
* `β`: the exponent
* `hβ`: `β` is not 0

The result is `¬ AxiomD5Shift (powerLaw β)`. -/
theorem powerLaw_not_axiomD5Shift (hA : ∃ a b : A, a ≠ b) {β : ℝ} (hβ : β ≠ 0) :
    ¬ AxiomD5Shift (powerLaw β : DecisionRule ℝ A) := by
  intro h
  have h1 := luceRule_ratio_of_invariant hA (fun c _ => powerWeight_pos β c) (h 1)
    (y := 1) (z := 2) (Set.mem_Ioi.2 one_pos) (Set.mem_Ioi.2 two_pos)
    (Set.mem_Ioi.2 (by norm_num)) (Set.mem_Ioi.2 (by norm_num))
  rw [powerWeight_of_pos β (c := 1 + 1) (by norm_num), powerWeight_of_pos β two_pos,
    powerWeight_of_pos β (c := 2 + 1) (by norm_num), powerWeight_of_pos β one_pos, Real.one_rpow,
    mul_one, ← Real.mul_rpow (by norm_num) (by norm_num)] at h1
  have h2 := (Real.rpow_left_inj (by norm_num) (by norm_num) (neg_ne_zero.2 hβ)).1 h1
  norm_num at h2

/-- The exponential rule with a parameter that is not 0 does not meet (D5), for at least two
actions.

* `A`: the actions
* `hA`: there are two different actions
* `β`: the parameter
* `hβ`: `β` is not 0

The result is `¬ AxiomD5 (expRule β)`. -/
theorem expRule_not_axiomD5 (hA : ∃ a b : A, a ≠ b) {β : ℝ} (hβ : β ≠ 0) :
    ¬ AxiomD5 (expRule β : DecisionRule ℝ A) := by
  intro h
  have h1 := luceRule_ratio_of_invariant hA (fun _ _ => Real.exp_pos _) (h 2 two_pos)
    (y := 1) (z := 2) (Set.mem_Ioi.2 one_pos) (Set.mem_Ioi.2 two_pos)
    (Set.mem_Ioi.2 (by norm_num)) (Set.mem_Ioi.2 (by norm_num))
  rw [← Real.exp_add, ← Real.exp_add] at h1
  have h2 := Real.exp_injective h1
  exact hβ (by linarith)

/-- **No family of exponential rules but the uniform one meets (D7)**: whatever the parameter
`n β` of the rule for `β`, the family has (D7) only if `n β = 0` for every `β > 0`.

* `A`: the actions
* `hA`: there are two different actions
* `n`: the parameter of the exponential rule, as a function of `β`
* `h`: (D7) for the family
* `β`: a parameter of the family
* `hβ`: `β` is positive

The result is `n β = 0`. -/
theorem expRule_axiomD7_zero (hA : ∃ a b : A, a ≠ b) {n : ℝ → ℝ}
    (h : AxiomD7 fun β => (expRule (n β) : DecisionRule ℝ A)) {β : ℝ} (hβ : 0 < β) :
    n β = 0 := by
  obtain ⟨a, b, hab⟩ := hA
  have key : ∀ y : ℝ, 0 < y → n (β / 2) * (y ^ (2 : ℝ) - 1) = n β * (y - 1) := by
    intro y hy
    obtain ⟨e, ea, eb⟩ := exists_pair_data hab (1 : ℝ) y
    have hm : IsMenu costs [a, b] e :=
      isMenu_pair hab (by rw [ea]; exact Set.mem_Ioi.2 one_pos) (by rw [eb]; exact hy)
    have h1 := h β 2 hβ two_pos [a, b] e hm a (by simp)
    have p1 := (actProb_luceRule_pair (fun c => Real.exp (-(n (β / 2) * c))) hab
      fun c => e c ^ (2 : ℝ)).1
    have p2 := (actProb_luceRule_pair (fun c => Real.exp (-(n β * c))) hab e).1
    have h2 := (p1.symm.trans h1).trans p2
    simp only [ea, eb, Real.one_rpow] at h2
    rw [div_eq_div_iff (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
      (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne', mul_add, mul_add, mul_comm
      (Real.exp (-(n (β / 2) * 1))) (Real.exp (-(n β * 1))), add_right_inj, ← Real.exp_add,
      ← Real.exp_add] at h2
    have h3 := Real.exp_injective h2
    linarith
  have h2 := key 2 two_pos
  have h3 := key 3 three_pos
  rw [Real.rpow_two] at h2 h3
  linarith

/-- The family of the exponential rules does not meet (D7), for at least two actions.

* `A`: the actions
* `hA`: there are two different actions

The result is `¬ AxiomD7 fun β => expRule β`. -/
theorem expRule_not_axiomD7 (hA : ∃ a b : A, a ≠ b) :
    ¬ AxiomD7 fun β => (expRule β : DecisionRule ℝ A) := fun h =>
  one_ne_zero (expRule_axiomD7_zero hA (n := fun β => β) h one_pos)

/-! ### The uniform rule -/

/-- The uniform rule meets (D2), (D3) and (D4).

* `A`: the actions

The result is the conjunction. -/
theorem uniformRule_axiomD234 : AxiomD2 costs (uniformRule : DecisionRule ℝ A) ∧
    AxiomD3 costs (uniformRule : DecisionRule ℝ A) ∧
      AxiomD4 costs (uniformRule : DecisionRule ℝ A) :=
  ⟨luceRule_one_sameOn_uniformRule.axiomD2 (luceRule_axiomD2 _ _),
    luceRule_one_sameOn_uniformRule.axiomD3 (luceRule_axiomD3 fun _ _ => one_pos),
    luceRule_one_sameOn_uniformRule.axiomD4 (luceRule_axiomD4 _ _)⟩

/-- The uniform rule meets (D5), (D5′), (D6) and, as a constant family, (D7).

* `A`: the actions

The result is the conjunction. -/
theorem uniformRule_axiomD567 : AxiomD5 (uniformRule : DecisionRule ℝ A) ∧
    AxiomD5Shift (uniformRule : DecisionRule ℝ A) ∧
      AxiomD6 costs id (uniformRule : DecisionRule ℝ A) ∧
        AxiomD7 fun _ => (uniformRule : DecisionRule ℝ A) :=
  ⟨fun _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl,
    luceRule_one_sameOn_uniformRule.axiomD6
      (luceRule_axiomD6 (fun _ _ => one_pos) fun _ _ _ _ _ => le_rfl),
    fun _ _ _ _ _ _ _ _ _ => rfl⟩

/-- The uniform rule does not meet the strict (D6), for at least two actions.

* `A`: the actions
* `hA`: there are two different actions

The result is `¬ AxiomD6Strict costs id uniformRule`. -/
theorem uniformRule_not_axiomD6Strict (hA : ∃ a b : A, a ≠ b) :
    ¬ AxiomD6Strict costs id (uniformRule : DecisionRule ℝ A) := fun h =>
  lt_irrefl _ (luceRule_weight_lt hA (fun _ _ => one_pos)
    (luceRule_one_sameOn_uniformRule.symm.axiomD6Strict h) (Set.mem_Ioi.2 one_pos)
    (Set.mem_Ioi.2 two_pos) one_lt_two)

/-! ### The least cost with uniform ties -/

/-- The probability of an action of least cost under the rule of least cost with uniform ties.

* `A`: the actions
* `l`: the available actions
* `hl`: `l` lists no action twice
* `c`: the costs
* `a`: the action
* `ha`: `a` is one of the actions of least cost

The result is one over the number of the actions of least cost. -/
theorem actProb_leastRule_of_mem {l : List A} (hl : l.Nodup) {c : A → ℝ} {a : A}
    (ha : a ∈ leastActions l c) :
    actProb (leastRule uniformTie) l c a = 1 / ((leastActions l c).length : ℝ) :=
  FinDist.toFinsupp_ofFn (hl.filter _) (fun _ => 1 / ((leastActions l c).length : ℝ)) ha

/-- The probability of any other action under the rule of least cost is 0.

* `A`: the actions
* `l`: the available actions
* `c`: the costs
* `a`: the action
* `ha`: `a` is not one of the actions of least cost

The result is `actProb (leastRule uniformTie) l c a = 0`. -/
theorem actProb_leastRule_of_not_mem {l : List A} {c : A → ℝ} {a : A}
    (ha : a ∉ leastActions l c) : actProb (leastRule uniformTie) l c a = 0 := by
  by_contra h
  exact ha (uniformTie_isTie.onList _ a
    (FinDist.charges_of_mem_support (Finsupp.mem_support_iff.2 h)))

/-- **The rule of least cost reads the order of the costs only**: assignments of costs that order
the available actions in the same way give the same weighted list.

* `A`: the actions
* `t`: the tie rule
* `l`: the available actions
* `c`, `c'`: two assignments of costs
* `h`: they order the actions of `l` in the same way

The result is `leastRule t l c' = leastRule t l c`. -/
theorem leastRule_ordinal (t : TieRule ℝ A) {l : List A} {c c' : A → ℝ}
    (h : ∀ a ∈ l, ∀ b ∈ l, c' a ≤ c' b ↔ c a ≤ c b) : leastRule t l c' = leastRule t l c := by
  refine congrArg t (List.filter_congr fun a ha => ?_)
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun hq b hb => (h a ha b hb).1 (hq b hb), fun hq b hb => (h a ha b hb).2 (hq b hb)⟩

/-- The rule of least cost with uniform ties meets (D2).

* `A`: the actions

The result is `AxiomD2 costs (leastRule uniformTie)`. -/
theorem leastRule_axiomD2 : AxiomD2 costs (leastRule uniformTie : DecisionRule ℝ A) := by
  intro σ l l' c c' hm hm' hp hc a ha
  have hmem : ∀ b, b ∈ leastActions l' c' ↔ b ∈ (leastActions l c).map σ := by
    intro b
    rw [mem_leastActions, List.mem_map, hp.mem_iff, List.mem_map]
    constructor
    · rintro ⟨⟨d, hd, rfl⟩, hmin⟩
      refine ⟨d, mem_leastActions.2 ⟨hd, fun e he => ?_⟩, rfl⟩
      have := hmin (σ e) (hp.mem_iff.2 (List.mem_map_of_mem he))
      rwa [hc d hd, hc e he] at this
    · rintro ⟨d, hd, rfl⟩
      obtain ⟨hd1, hd2⟩ := mem_leastActions.1 hd
      refine ⟨⟨d, hd1, rfl⟩, fun e he => ?_⟩
      obtain ⟨e', he', rfl⟩ := List.mem_map.1 (hp.mem_iff.1 he)
      rw [hc d hd1, hc e' he']
      exact hd2 e' he'
  have hnd : ((leastActions l c).map σ).Nodup :=
    (hp.nodup_iff.1 hm'.nodup).sublist (List.filter_sublist.map σ)
  have hperm : (leastActions l' c').Perm ((leastActions l c).map σ) :=
    (List.perm_ext_iff_of_nodup (hm'.nodup.filter _) hnd).2 hmem
  by_cases h : a ∈ leastActions l c
  · rw [actProb_leastRule_of_mem hm.nodup h,
      actProb_leastRule_of_mem hm'.nodup ((hmem _).2 (List.mem_map_of_mem h)), hperm.length_eq,
      List.length_map]
  · rw [actProb_leastRule_of_not_mem h, actProb_leastRule_of_not_mem fun h' => ?_]
    obtain ⟨h1, h2⟩ := mem_leastActions.1 h'
    exact h (mem_leastActions.2 ⟨ha, fun e he => by
      have := h2 (σ e) (hp.mem_iff.2 (List.mem_map_of_mem he))
      rwa [hc a ha, hc e he] at this⟩)

/-- Under the rule of least cost two available actions with the same cost have the same
probability, and an action with a higher cost than another has the probability 0.

* `A`: the actions
* `l`: the available actions
* `hl`: `l` lists no action twice
* `c`: the costs
* `a`, `b`: two actions
* `ha`, `hb`: they are available

The result: the two statements. -/
theorem actProb_leastRule_compare {l : List A} (hl : l.Nodup) (c : A → ℝ) {a b : A} (ha : a ∈ l)
    (hb : b ∈ l) :
    (c a = c b → actProb (leastRule uniformTie) l c a = actProb (leastRule uniformTie) l c b) ∧
      (c a < c b → actProb (leastRule uniformTie) l c b = 0) := by
  refine ⟨fun h => ?_, fun h => actProb_leastRule_of_not_mem fun hb' =>
    absurd ((mem_leastActions.1 hb').2 a ha) (not_le.2 h)⟩
  have hiff : a ∈ leastActions l c ↔ b ∈ leastActions l c := by
    rw [mem_leastActions, mem_leastActions, h]
    exact ⟨fun h' => ⟨hb, h'.2⟩, fun h' => ⟨ha, h'.2⟩⟩
  by_cases h' : a ∈ leastActions l c
  · rw [actProb_leastRule_of_mem hl h', actProb_leastRule_of_mem hl (hiff.1 h')]
  · rw [actProb_leastRule_of_not_mem h', actProb_leastRule_of_not_mem fun hb' => h' (hiff.2 hb')]

/-- The rule of least cost with uniform ties meets (D4), in its multiplied form.

* `A`: the actions

The result is `AxiomD4 costs (leastRule uniformTie)`. -/
theorem leastRule_axiomD4 : AxiomD4 costs (leastRule uniformTie : DecisionRule ℝ A) := by
  intro l l' c hm hm' a b ha hb ha' hb'
  rcases lt_trichotomy (c a) (c b) with h | h | h
  · rw [(actProb_leastRule_compare hm.nodup c ha hb).2 h,
      (actProb_leastRule_compare hm'.nodup c ha' hb').2 h, mul_zero, zero_mul]
  · rw [(actProb_leastRule_compare hm.nodup c ha hb).1 h,
      (actProb_leastRule_compare hm'.nodup c ha' hb').1 h]
  · rw [(actProb_leastRule_compare hm.nodup c hb ha).2 h,
      (actProb_leastRule_compare hm'.nodup c hb' ha').2 h, mul_zero, zero_mul]

/-- The rule of least cost with uniform ties meets (D5), (D5′) and, as a constant family, (D7):
these transformations keep the order of the costs.

* `A`: the actions

The result is the conjunction. -/
theorem leastRule_axiomD57 : AxiomD5 (leastRule uniformTie : DecisionRule ℝ A) ∧
    AxiomD5Shift (leastRule uniformTie : DecisionRule ℝ A) ∧
      AxiomD7 fun _ => (leastRule uniformTie : DecisionRule ℝ A) := by
  refine ⟨fun k hk l c _ _ a _ => ?_, fun t l c _ _ a _ => ?_, fun β t _ ht l c hm a _ => ?_⟩
  · rw [actProb, actProb, leastRule_ordinal uniformTie fun a _ b _ => mul_le_mul_iff_right₀ hk]
  · rw [actProb, actProb, leastRule_ordinal uniformTie fun a _ b _ => add_le_add_iff_right t]
  · show actProb (leastRule uniformTie) l (fun b => c b ^ t) a =
      actProb (leastRule uniformTie) l c a
    rw [actProb, actProb, leastRule_ordinal uniformTie fun a ha b hb =>
      Real.rpow_le_rpow_iff (le_of_lt (hm.mem a ha)) (le_of_lt (hm.mem b hb)) ht]

/-- The rule of least cost with uniform ties meets (D6).

* `A`: the actions

The result is `AxiomD6 costs id (leastRule uniformTie)`. -/
theorem leastRule_axiomD6 : AxiomD6 costs id (leastRule uniformTie : DecisionRule ℝ A) := by
  intro l c hm a ha b hb hab
  rcases eq_or_lt_of_le hab with h | h
  · exact ((actProb_leastRule_compare hm.nodup c ha hb).1 h).ge
  · rw [(actProb_leastRule_compare hm.nodup c ha hb).2 h]
    exact ((leastRule_isRule uniformTie_isTie).isRuleOn costs).actProb_nonneg hm a

/-- The rule of least cost does not meet (D3), for at least two actions.

* `A`: the actions
* `hA`: there are two different actions

The result is `¬ AxiomD3 costs (leastRule uniformTie)`. -/
theorem leastRule_not_axiomD3 (hA : ∃ a b : A, a ≠ b) :
    ¬ AxiomD3 costs (leastRule uniformTie : DecisionRule ℝ A) := by
  intro h
  obtain ⟨a, b, hab⟩ := hA
  obtain ⟨e, ea, eb⟩ := exists_pair_data hab (1 : ℝ) 2
  have hm : IsMenu costs [a, b] e := isMenu_pair hab (by rw [ea]; exact Set.mem_Ioi.2 one_pos)
    (by rw [eb]; exact Set.mem_Ioi.2 two_pos)
  refine absurd (h _ _ hm b (by simp)) (not_lt.2 (le_of_eq ?_))
  exact (actProb_leastRule_compare hm.nodup e (a := a) (by simp) (by simp)).2
    (by rw [ea, eb]; exact one_lt_two)

/-- The rule of least cost with uniform ties does not meet the strict (D6), for at least three
actions: two actions that are not best are tied at the probability 0.

* `A`: the actions
* `hA`: there are three different actions

The result is `¬ AxiomD6Strict costs id (leastRule uniformTie)`. -/
theorem leastRule_not_axiomD6Strict (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) :
    ¬ AxiomD6Strict costs id (leastRule uniformTie : DecisionRule ℝ A) := by
  classical
  intro h
  obtain ⟨a, b, z, hab, haz, hbz⟩ := hA
  obtain ⟨e, ea, eb, ez⟩ : ∃ e : A → ℝ, e a = 1 ∧ e b = 2 ∧ e z = 3 :=
    ⟨fun c => if c = a then 1 else if c = b then 2 else 3, by simp, by simp [hab.symm],
      by simp [haz.symm, hbz.symm]⟩
  have hm : IsMenu costs [a, b, z] e :=
    ⟨by simp, by simp [hab, haz, hbz], by simp [ea, eb, ez]⟩
  have h1 := h _ _ hm b (by simp) z (by simp) (by rw [eb, ez]; norm_num)
  rw [(actProb_leastRule_compare hm.nodup e (a := a) (b := b) (by simp) (by simp)).2
      (by rw [ea, eb]; norm_num),
    (actProb_leastRule_compare hm.nodup e (a := a) (b := z) (by simp) (by simp)).2
      (by rw [ea, ez]; norm_num)] at h1
  exact lt_irrefl _ h1

end SafeAgents

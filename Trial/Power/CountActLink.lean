import Trial.Power.CountActTree

/-!
# Trial: step G6, the split at any action and depth, and the link to the Round models (wave 12)

* `ActTreeSplit θ`: the relation "one action of one state, anywhere in the tree, is split into
  two copies", up to the order of the actions and of the successors (a relation, ruling 107).
  `actTreeCount_of_split`: the count `actTreeCount θ` is invariant under it.
* `actTreeCount_split_cross`: the two readings exclude each other: for `θ ≠ θ'` and `ζ ≠ 0` the
  count `actTreeCount θ` changes under a split read with `θ'`.
* `roundActTree`: the tree of a Round model below a state. The goals of a Round model are sets of
  states, so no action of the human is distinguished: each state has one action of volume 1.
  `actTreeCount_roundActTree`: there the count is the library's candidate `n2Count`, for both
  readings of `θ`; so unit weights give back the count without weights on every Round model.

**Status**: proved in Lean, with the standard axioms only.  `ActTreeSplit` and `roundActTree` are
for review.
-/

namespace SafeAgents

/-! ### The split anywhere in a tree -/

/-- the count does not depend on the order of the actions of the root.

* `θ`, `ζ`, `p₀`: as in `actTreeCount`
* `n`: the bound of the depth (implicit)
* `l`, `l'`: two lists of actions (implicit)
* `h`: `l'` is a permutation of `l`

The result is the equality of the two counts. -/
theorem actTreeCount_actions_perm (θ ζ p₀ : ℝ) {n : ℕ} {l l' : List (ℝ × List (ℝ × ℝ × ActTreeN n))}
    (h : l.Perm l') :
    actTreeCount θ ζ p₀ (n + 1) (ActTreeN.mk l) = actTreeCount θ ζ p₀ (n + 1) (ActTreeN.mk l') := by
  rw [actTreeCount_mk, actTreeCount_mk]
  exact congrArg (1 + ·) (h.map _).sum_eq

/-- **One action is split into two copies, anywhere in the tree** (a meaning for review), read with
the share exponent `θ`, up to the order of the actions and of the successors.

Why this form: a split is a change of the model, so it is a relation (ruling 107); at the root an
action of volume `v₁ + v₂` with positive aim probabilities becomes two actions of volumes `v₁` and
`v₂`, the copy `i` aimed at with `aim · (vᵢ / (v₁ + v₂))^θ`; or one subtree is changed in this way.

* `θ`: the share exponent
* `n`: the bound of the depth
* the other arguments: the tree and the tree after the split

The result is that proposition. -/
def ActTreeSplit (θ : ℝ) : (n : ℕ) → ActTreeN n → ActTreeN n → Prop
  | 0, _, _ => False
  | n + 1, t, t' =>
    (∃ (v₁ v₂ : ℝ) (cs : List (ℝ × ℝ × ActTreeN n)) (rest : List (ℝ × List (ℝ × ℝ × ActTreeN n))),
      0 < v₁ ∧ 0 < v₂ ∧ (∀ c ∈ cs, 0 < c.2.1) ∧ List.Perm t ((v₁ + v₂, cs) :: rest) ∧
        List.Perm t' ((v₁, scaleAim θ (v₁ / (v₁ + v₂)) cs)
          :: (v₂, scaleAim θ (v₂ / (v₁ + v₂)) cs) :: rest)) ∨
    ∃ (v m q : ℝ) (u u' : ActTreeN n) (cs₁ cs₂ : List (ℝ × ℝ × ActTreeN n))
      (rest : List (ℝ × List (ℝ × ℝ × ActTreeN n))), ActTreeSplit θ n u u' ∧
        List.Perm t ((v, cs₁ ++ (m, q, u) :: cs₂) :: rest) ∧
        List.Perm t' ((v, cs₁ ++ (m, q, u') :: cs₂) :: rest)

/-- **The count is invariant under the split of any action at any depth**, read with the same
share exponent `θ`.

* `θ`, `ζ`, `p₀`: as in `actTreeCount`
* `n`: the bound of the depth
* `t`, `t'`: the tree and the tree after the split
* `h`: `t'` arises from `t` by the split of one action

The result is the equality of the two counts. -/
theorem actTreeCount_of_split (θ ζ p₀ : ℝ) (n : ℕ) (t t' : ActTreeN n) (h : ActTreeSplit θ n t t') :
    actTreeCount θ ζ p₀ n t = actTreeCount θ ζ p₀ n t' := by
  induction n with
  | zero => exact h.elim
  | succ n ih =>
    rcases h with ⟨v₁, v₂, cs, rest, h₁, h₂, hq, ht, ht'⟩ |
      ⟨v, m, q, u, u', cs₁, cs₂, rest, hu, ht, ht'⟩
    · exact (actTreeCount_actions_perm θ ζ p₀ ht).trans
        ((actTreeCount_split θ ζ p₀ h₁ h₂ cs rest hq).symm.trans
          (actTreeCount_actions_perm θ ζ p₀ ht').symm)
    · refine (actTreeCount_actions_perm θ ζ p₀ ht).trans
        (Eq.trans ?_ (actTreeCount_actions_perm θ ζ p₀ ht').symm)
      simp only [actTreeCount_mk, List.map_cons, List.map_append, List.sum_cons, List.sum_append,
        ih u u' hu]

/-- **The two readings exclude each other**: the count read with `θ` is not invariant under the
split read with another exponent `θ'`.

* `θ`, `θ'`, `ζ`, `p₀`: the two share exponents, the exponent and the precision
* `hθ`: `θ ≠ θ'`
* `hζ`: `ζ ≠ 0`
* `hp`: `p₀ ≠ 0`

The result: some tree of depth 1 and a split of it read with `θ'` have different counts. -/
theorem actTreeCount_split_cross {θ θ' ζ p₀ : ℝ} (hθ : θ ≠ θ') (hζ : ζ ≠ 0) (hp : p₀ ≠ 0) :
    ∃ t t' : ActTreeN 1, ActTreeSplit θ' 1 t t' ∧
      actTreeCount θ ζ p₀ 1 t ≠ actTreeCount θ ζ p₀ 1 t' := by
  let cs : List (ℝ × ℝ × ActTreeN 0) := [(p₀, 1, ())]
  refine ⟨ActTreeN.mk [((1 / 2 : ℝ) + 1 / 2, cs)], ActTreeN.mk [((1 / 2 : ℝ),
    scaleAim θ' ((1 / 2) / (1 / 2 + 1 / 2)) cs), ((1 / 2 : ℝ),
    scaleAim θ' ((1 / 2) / (1 / 2 + 1 / 2)) cs)], Or.inl ⟨1 / 2, 1 / 2, cs, [], by norm_num,
    by norm_num, by simp [cs], List.Perm.refl _, List.Perm.refl _⟩, ?_⟩
  have h2 : (0 : ℝ) < 1 / 2 := by norm_num
  have e : ((1 / 2 : ℝ) / (1 / 2 + 1 / 2)) = 1 / 2 := by norm_num
  have e1 : ((1 / 2 : ℝ) + 1 / 2) = 1 := by norm_num
  have key : (1 / 2 : ℝ) ^ (1 - θ * ζ) * ((1 / 2 : ℝ) ^ θ') ^ ζ
      = (1 / 2 : ℝ) ^ (1 + (θ' - θ) * ζ) := by
    rw [← Real.rpow_mul h2.le, ← Real.rpow_add h2]
    congr 1
    ring
  rw [actTreeCount_mk, actTreeCount_mk]
  simp only [scaleAim, cs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, e,
    div_self hp, Real.one_rpow, one_mul, mul_one, actTreeCount, key]
  rw [e1, Real.one_rpow, Real.rpow_add h2, Real.rpow_one]
  intro h
  have h1 : (1 / 2 : ℝ) ^ ((θ' - θ) * ζ) = 1 := by linarith
  exact mul_ne_zero (sub_ne_zero.2 hθ.symm) hζ
    ((Real.rpow_right_inj h2 (by norm_num)).1 (h1.trans (Real.rpow_zero _).symm))

/-! ### The link to the Round models -/

section Round

variable {n : ℕ} {St Ar Ah Γ : Type}

/-- **The tree of a Round model below a state** (a meaning for review), to the depth `k`: each
state has one action of volume 1, whose successors are the successors of the state in the model,
of mass `p₀`, with the discounted aim probabilities `a · q_h(s, c)`.

Why one action: the goals of a Round model are sets of states, so the model distinguishes no
action of the human in the aim probabilities.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the states, the actions of the robot and of
  the humans, and the goal labels (implicit)
* `M`: the model
* `πr`: the robot's policy
* `h`: the human
* `a`, `p₀`: the discount factor and the precision
* `k`: the depth
* the last argument: the state

The result is a tree of depth at most `k`. -/
noncomputable def roundActTree (M : RoundModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar)
    (h : Fin n) (a p₀ : ℝ) : (k : ℕ) → St → ActTreeN k
  | 0, _ => ()
  | k + 1, s => ActTreeN.mk [(1, (M.children s).toList.map fun c =>
      (p₀, a * M.aimProb πr h s c, roundActTree M πr h a p₀ k c))]

/-- the count on the tree of a Round model is the fold of the rule N2, at every depth.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `roundActTree` (implicit)
* `θ`, `ζ`: the share exponent and the exponent
* `M`, `πr`, `h`: the model, the robot's policy and the human
* `a`: the discount factor
* `p₀`: the precision (implicit)
* `hp`: `p₀ ≠ 0`
* `k`, `s`: the depth and the state

The result is the equality of the count and of `treeFold` with the rule `n2Rule a ζ`. -/
theorem actTreeCount_roundActTree_fold (θ ζ : ℝ) (M : RoundModel n St Ar Ah Γ ℝ)
    (πr : St → FinDist ℝ Ar) (h : Fin n) (a : ℝ) {p₀ : ℝ} (hp : p₀ ≠ 0) (k : ℕ) (s : St) :
    actTreeCount θ ζ p₀ k (roundActTree M πr h a p₀ k s) = M.treeFold πr h (n2Rule a ζ) k s := by
  induction k generalizing s with
  | zero => simp [actTreeCount, RoundModel.treeFold, n2Rule]
  | succ k ih =>
    rw [roundActTree, actTreeCount_unit θ ζ hp _ (by simp), RoundModel.treeFold]
    have e : (((M.children s).toList.map fun c =>
        (p₀, a * M.aimProb πr h s c, roundActTree M πr h a p₀ k c)).map fun c =>
          (c.2.1, actTreeCount θ ζ p₀ k c.2.2))
        = (M.children s).toList.map fun c =>
          (a * M.aimProb πr h s c, M.treeFold πr h (n2Rule a ζ) k c) := by
      rw [List.map_map]
      exact List.map_congr_left fun c _ => by simp only [Function.comp_apply, ih c]
    rw [e, ← Multiset.map_coe, Finset.coe_toList]
    simp only [n2Rule, Multiset.map_map, Function.comp_def, one_mul]

/-- **Unit weights give the library's candidate N2 on every Round model** (the link of step G6 to
the model type), for both readings of `θ`: the count on the tree of the model below `s`, to a depth
at least the rank of `s`, is `n2Count a ζ` at `s`.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `roundActTree` (implicit)
* `θ`, `ζ`: the share exponent and the exponent
* `M`: the model (implicit)
* `hM`: the laws of the form of `M`
* `πr`, `h`: the robot's policy and the human
* `a`: the discount factor
* `p₀`: the precision (implicit)
* `hp`: `p₀ ≠ 0`
* `k`, `s`: the depth and the state (implicit)
* `hk`: the rank of `s` is at most `k`

The result is the equality of the two counts. -/
theorem actTreeCount_roundActTree (θ ζ : ℝ) {M : RoundModel n St Ar Ah Γ ℝ}
    (hM : M.toRoundForm.WF) (πr : St → FinDist ℝ Ar) (h : Fin n) (a : ℝ) {p₀ : ℝ} (hp : p₀ ≠ 0)
    {k : ℕ} {s : St} (hk : M.rank s ≤ k) :
    actTreeCount θ ζ p₀ k (roundActTree M πr h a p₀ k s) = (n2Count a ζ).val M πr h s :=
  (actTreeCount_roundActTree_fold θ ζ M πr h a hp k s).trans
    (RoundModel.treeFold_eq_of_le hM πr h _ k (M.rank s) s hk le_rfl)

end Round

end SafeAgents

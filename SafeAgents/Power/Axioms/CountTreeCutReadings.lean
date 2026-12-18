import SafeAgents.Power.Axioms.CountTreeExamples

/-!
# (CN3) and the continuity of (CN4) on one model

Beside `AxiomCN3` and `AxiomCN4Cont` (readings on realised multisets), as `AxiomCN2Cut` stands
beside `AxiomCN2`: readings on the tree models of 𝒟₀ (`FinTree.treeModel`).

* `AxiomCN3Cut`: a child of `x` with the aim probability 0 and at least two other children adds
  nothing: cutting it off (`FinTree.cutAt`) leaves the count at `x`.
* `AxiomCN4ContTree`: the count at a state of a tree model is continuous in the aim
  probabilities `q ∈ [0, 1]^St` (so in those of one child and its subtree while the others stay).
* `mixCount a` meets both (`mixCount_cn3Cut`, `mixCount_cn4ContTree`): so in the readings on one
  model the second example of the note's Section 4.5 meets (CN0), (CN2), (CN3), continuity and
  (CN5) and fails (CN1) (`CountMixIndepOne`, `countMixIndepOne`). Tools: the goals of a state
  with at least two children (`depthProbs_treeModel_two`) and the sums `∑ a^k p^j` over the
  goals with their recursion (`powSum`, `powSum_eq`).

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

open FinTree

/-- **Axiom (CN3) on one model** (a reading beside `AxiomCN3`): in a tree model of 𝒟₀, a child
`c` of `x` with `q c = 0` beside at least two other children adds nothing: the count at `x` is
that of the tree in which `c` is cut off. With two other children the aim probabilities of the
children that stay are `q v` before and after the cut.

* `V`: the count

The result is that proposition. -/
def AxiomCN3Cut (V : RoundCountObject ℝ) : Prop :=
  ∀ {St : Type} [DecidableEq St] (T : FinTree St) (q : St → ℝ), (∀ v, 0 ≤ q v ∧ q v ≤ 1) →
    ∀ x c : St, T.par c = some x → q c = 0 → 2 ≤ ((T.kids x).filter fun v => v ≠ c).length →
      V.val (T.treeModel q) unitPolicy 0 x =
        V.val ((T.cutAt x fun v => decide (v = c)).treeModel q) unitPolicy 0 x

/-- **The continuity of Axiom (CN4) on one model** (a reading beside `AxiomCN4Cont`): the count
at a state of a tree model of 𝒟₀ is continuous in the aim probabilities `q ∈ [0, 1]^St`.

* `V`: the count

The result is that proposition. -/
def AxiomCN4ContTree (V : RoundCountObject ℝ) : Prop :=
  ∀ {St : Type} [DecidableEq St] (T : FinTree St) (x : St),
    ContinuousOn (fun q : St → ℝ => V.val (T.treeModel q) unitPolicy 0 x)
      {q | ∀ v, 0 ≤ q v ∧ q v ≤ 1}

/-- **the goals at a state with at least two children** of a tree model: `(0, 1)`, and those of
each child `c` one step deeper and with the probability multiplied by `q c`.

* `St`: the states (implicit)
* `[DecidableEq St]`: states are compared
* `T`: the tree
* `q`: the aim probabilities
* `hq`: `0 ≤ q v ≤ 1` for every `v`
* `x`: the state
* `h2`: `x` has at least two children

The result is the equation of `depthProbs` at `x` with that multiset. -/
theorem depthProbs_treeModel_two {St : Type} [DecidableEq St] (T : FinTree St) (q : St → ℝ)
    (hq : ∀ v, 0 ≤ q v ∧ q v ≤ 1) (x : St) (h2 : 2 ≤ (T.kids x).length) :
    (T.treeModel q).depthProbs unitPolicy 0 x = (0, 1) ::ₘ (↑(T.kids x) : Multiset St).bind
      fun c => ((T.treeModel q).depthProbs unitPolicy 0 c).map fun kp =>
        (kp.1 + 1, q c * kp.2) := by
  have hπ : IsPolicy (T.treeModel q).robotMenu (unitPolicy (K := ℝ)) :=
    unitPolicy_isPolicy _ fun _ => rfl
  rw [RoundModel.depthProbs_eq (treeModel_wf hq).form, treeModel_children_val]
  congr 1
  apply Multiset.bind_congr
  intro c hc
  have hc' := Multiset.mem_coe.1 hc
  obtain ⟨v, hv, hne⟩ := exists_ne_of_nodup_of_two_le (T.kids_nodup x) h2 c
  rw [treeModel_aimProb_of_sibling hπ 0 (mem_kids.1 hc') ⟨v, mem_kids.1 hv, hne⟩]

/-- **`mixCount a` meets (CN3) on one model**: the goals below the cut child have the
probability 0 and add 0; the others stay (`depthProbs_cutAt`).

* `a`: the discount

The result is `AxiomCN3Cut (mixCount a)`. -/
theorem mixCount_cn3Cut (a : ℝ) : AxiomCN3Cut (mixCount a) := by
  intro St _ T q hq x c hc hc0 h2
  set P : St → Bool := fun v => decide (v = c) with hP
  set H : St → Multiset (ℕ × ℝ) := fun v =>
    ((T.treeModel q).depthProbs unitPolicy 0 v).map fun kp => (kp.1 + 1, q v * kp.2) with hH
  have hlen := List.length_filter_le (fun v => decide (v ≠ c)) (T.kids x)
  have e₀ := depthProbs_treeModel_two T q hq x (by
    have : 3 ≤ (T.kids x).length := by
      have hsplit := List.length_eq_length_filter_add (fun v => decide (v ≠ c)) (l := T.kids x)
      have hcm : 1 ≤ ((T.kids x).filter fun v => !decide (v ≠ c)).length :=
        List.length_pos_iff.2 (List.ne_nil_of_mem (List.mem_filter.2
          ⟨mem_kids.2 hc, by simp⟩))
      omega
    omega)
  have hkc : (T.cutAt x P).kids x = (T.kids x).filter fun v => v ≠ c := by
    rw [kids_cutAt_self]
    simp [hP]
  have e₁ := depthProbs_treeModel_two (T.cutAt x P) q hq x (by rw [hkc]; exact h2)
  rw [hkc] at e₁
  have hb : ∀ v ∈ (↑((T.kids x).filter fun v => v ≠ c) : Multiset St),
      (((T.cutAt x P).treeModel q).depthProbs unitPolicy 0 v).map
        (fun kp => (kp.1 + 1, q v * kp.2)) = H v := by
    intro v hv
    have hv' := List.mem_filter.1 (Multiset.mem_coe.1 hv)
    rw [depthProbs_cutAt T q hq x P _ v (Nat.lt_succ_self _)
      (T.rank_lt x v (mem_kids.1 hv'.1))]
  rw [Multiset.bind_congr hb] at e₁
  have hsplit : (↑(T.kids x) : Multiset St) =
      ↑((T.kids x).filter fun v => v ≠ c) + ↑((T.kids x).filter fun v => !decide (v ≠ c)) := by
    rw [Multiset.coe_add, Multiset.coe_eq_coe]
    exact (List.filter_append_perm _ (T.kids x)).symm
  have hzero : (((↑((T.kids x).filter fun v => !decide (v ≠ c)) : Multiset St).bind H).map
      fun kp => a ^ kp.1 * ((kp.2 + kp.2 ^ 2) / 2)).sum = 0 := by
    apply Multiset.sum_eq_zero
    intro y hy
    obtain ⟨e, he, rfl⟩ := Multiset.mem_map.1 hy
    obtain ⟨v, hv, he⟩ := Multiset.mem_bind.1 he
    have hvc : v = c := by simpa using (List.mem_filter.1 (Multiset.mem_coe.1 hv)).2
    obtain ⟨kp, -, rfl⟩ := Multiset.mem_map.1 he
    simp [hvc, hc0]
  simp only [mixCount]
  rw [e₀, e₁, hsplit, Multiset.add_bind, Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons,
    Multiset.sum_cons, Multiset.map_add, Multiset.sum_add, hzero, add_zero]

/-- **the sum `∑ a^k p^j` over the goals** at a state of a tree model.

* `St`: the states (implicit)
* `[DecidableEq St]`: states are compared
* `T`: the tree
* `q`: the aim probabilities
* `a`: the discount
* `j`: the power of the probability
* `w`: the state

The result is a real. -/
noncomputable def powSum {St : Type} [DecidableEq St] (T : FinTree St) (q : St → ℝ) (a : ℝ)
    (j : ℕ) (w : St) : ℝ :=
  (((T.treeModel q).depthProbs unitPolicy 0 w).map fun kp => a ^ kp.1 * kp.2 ^ j).sum

/-- **the recursion of `powSum`**: `1` and, for each child `c`, `a q_c^j` times its sum, with
the aim probability `q_c = q c + (1 − q c if c is an only child)` (`treeModel_aimProb`).

* `St`: the states (implicit)
* `[DecidableEq St]`: states are compared
* `T`: the tree
* `q`: the aim probabilities
* `hq`: `0 ≤ q v ≤ 1` for every `v`
* `a`: the discount
* `j`: the power
* `w`: the state

The result is the equation of `powSum T q a j w` with that sum. -/
theorem powSum_eq {St : Type} [DecidableEq St] (T : FinTree St) (q : St → ℝ)
    (hq : ∀ v, 0 ≤ q v ∧ q v ≤ 1) (a : ℝ) (j : ℕ) (w : St) :
    powSum T q a j w = 1 + ((T.kids w).map fun c =>
      a * (q c + if T.spill w c = c then 1 - q c else 0) ^ j * powSum T q a j c).sum := by
  have hπ : IsPolicy (T.treeModel q).robotMenu (unitPolicy (K := ℝ)) :=
    unitPolicy_isPolicy _ fun _ => rfl
  unfold powSum
  rw [RoundModel.depthProbs_eq (treeModel_wf hq).form, treeModel_children_val,
    Multiset.map_cons, Multiset.sum_cons, Multiset.map_bind, Multiset.sum_bind, Multiset.map_coe,
    Multiset.sum_coe, pow_zero, one_pow, mul_one]
  refine congrArg (1 + ·) (congrArg List.sum (List.map_congr_left fun c hc => ?_))
  rw [treeModel_aimProb hπ 0 (mem_kids.1 hc), Multiset.map_map, ← Multiset.sum_map_mul_left]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun kp _ => ?_)
  simp only [Function.comp_apply, mul_pow, pow_succ]
  ring

/-- **`powSum` is continuous in the aim probabilities**, at every state of rank below `k`.

* `St`: the states (implicit)
* `[DecidableEq St]`: states are compared
* `T`: the tree
* `a`: the discount
* `j`: the power
* `k`: a bound on the rank (for the induction)
* `w`: the state

The result is the continuity of `q ↦ powSum T q a j w` on `[0, 1]^St`. -/
theorem powSum_continuousOn {St : Type} [DecidableEq St] (T : FinTree St) (a : ℝ) (j : ℕ) :
    ∀ k w, T.rank w < k →
      ContinuousOn (fun q => powSum T q a j w) {q : St → ℝ | ∀ v, 0 ≤ q v ∧ q v ≤ 1} := by
  intro k
  induction k with
  | zero => intro w hw; omega
  | succ k ih =>
    intro w hw
    refine ContinuousOn.congr (f := fun q => 1 + ((T.kids w).map fun c =>
      a * (q c + if T.spill w c = c then 1 - q c else 0) ^ j * powSum T q a j c).sum) ?_
      fun q hq => powSum_eq T q hq a j w
    refine continuousOn_const.add (continuousOn_list_sum _ fun c hc => ?_)
    have hr : T.rank c < T.rank w := T.rank_lt w c (mem_kids.1 hc)
    have haim : Continuous fun q : St → ℝ => q c + if T.spill w c = c then 1 - q c else 0 := by
      split_ifs
      · exact (continuous_apply c).add (continuous_const.sub (continuous_apply c))
      · exact (continuous_apply c).add continuous_const
    exact (continuous_const.mul (haim.pow j)).continuousOn.mul (ih c (by omega))

/-- **`mixCount a` meets the continuity of (CN4) on one model**: its value is
`(∑ a^k p + ∑ a^k p²)/2`, and both sums are continuous (`powSum_continuousOn`).

* `a`: the discount

The result is `AxiomCN4ContTree (mixCount a)`. -/
theorem mixCount_cn4ContTree (a : ℝ) : AxiomCN4ContTree (mixCount a) := by
  intro St _ T x
  have he : ∀ q : St → ℝ, (mixCount a).val (T.treeModel q) unitPolicy 0 x =
      (powSum T q a 1 x + powSum T q a 2 x) * (1 / 2) := by
    intro q
    simp only [mixCount, powSum]
    rw [← Multiset.sum_map_add, ← Multiset.sum_map_mul_right]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun kp _ => ?_)
    ring
  simp only [he]
  exact ((powSum_continuousOn T a 1 _ x (Nat.lt_succ_self _)).add
    (powSum_continuousOn T a 2 _ x (Nat.lt_succ_self _))).mul continuousOn_const

/-- **The example of 4.5 in the readings on one model**: `mixCount a` meets (CN0), (CN2) and
(CN3) on one model (`AxiomCN2Cut`, `AxiomCN3Cut`), the continuity of (CN4) on one model
(`AxiomCN4ContTree`) and (CN5) on `singletonTreeDomain`, and fails (CN1).

**Status**: proved in Lean (`countMixIndepOne`).

The result is the proposition. -/
def CountMixIndepOne : Prop :=
  ∀ a : ℝ, 0 < a →
    AxiomCN0 (mixCount a) singletonTreeDomain ∧ AxiomCN2Cut (mixCount a) ∧
      AxiomCN3Cut (mixCount a) ∧ AxiomCN4ContTree (mixCount a) ∧
      AxiomCN5 (mixCount a) singletonTreeDomain ∧ ¬ AxiomCN1 (mixCount a) singletonTreeDomain

/-- `CountMixIndepOne` holds (`mixCount_cn0`, `mixCount_cn2Cut`, `mixCount_cn3Cut`,
`mixCount_cn4ContTree`, `mixCount_cn5`, `mixCount_not_cn1`).

The result is `CountMixIndepOne`. -/
theorem countMixIndepOne : CountMixIndepOne :=
  fun _ ha => ⟨mixCount_cn0 _, mixCount_cn2Cut _, mixCount_cn3Cut _, mixCount_cn4ContTree _,
    mixCount_cn5 _, mixCount_not_cn1 ha⟩

end SafeAgents

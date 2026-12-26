import SafeAgents.Power.Axioms.CountTreeModel
import SafeAgents.Power.TrajCountPaths

/-!
# Trial: step G4: the tree of all sequences of labels (wave 12)

`seqTree Lb k`: the tree whose nodes are the lists of at most `k` labels from `Lb`; the children of
a list append one label. Let `P` be a function of the lists with `P([]) = 1` that is non-negative
and does not increase when a label is appended. With the aim probability `P(l ++ [o]) / P(l)` for
the child `l ++ [o]` the path from the root to `l` has the probability `P(l)`
(`sum_depthProbs_seqTree`), if there are at least two labels (an only child is reached surely).
`Trial/Power/CountInfoC1.lean` uses this for the sequences of observations.

**Status**: proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

/-! ### The tree -/

/-- the lists of at most `k` labels from `Lb`, the nodes of the tree.

* `Λ`: the labels (implicit)
* `Lb`: the listed labels
* `k`: the bound on the length

The result is a type with finitely many members. -/
abbrev SeqNode {Λ : Type} (Lb : List Λ) (k : ℕ) : Type := {l : List Λ // l ∈ listsUpTo Lb k}

/-- a list without its last label is a node.

* `Λ`: the labels (implicit)
* `Lb`: the listed labels (implicit)
* `k`: the bound on the length (implicit)
* `l`: the list (implicit)
* `hl`: it is a node

The result is `l.dropLast ∈ listsUpTo Lb k`. -/
theorem dropLast_mem_listsUpTo {Λ : Type} {Lb : List Λ} {k : ℕ} {l : List Λ}
    (hl : l ∈ listsUpTo Lb k) : l.dropLast ∈ listsUpTo Lb k := by
  obtain ⟨h1, h2⟩ := mem_listsUpTo.1 hl
  refine mem_listsUpTo.2 ⟨?_, fun o ho => h2 o (List.dropLast_subset l ho)⟩
  rw [List.length_dropLast]
  omega

/-- **the tree of the lists of at most `k` labels**: the parent of a list is the list without its
last label.

* `Λ`: the labels (implicit)
* `Lb`: the listed labels
* `k`: the bound on the length
* `hLb`: no label is listed twice

The result is a finite tree. -/
def seqTree {Λ : Type} (Lb : List Λ) (k : ℕ) (hLb : Lb.Nodup) : FinTree (SeqNode Lb k) where
  all := (listsUpTo Lb k).attach
  all_nodup := List.nodup_attach.2 (listsUpTo_nodup hLb k)
  mem_all := List.mem_attach _
  par v := if v.1.isEmpty then none else some ⟨v.1.dropLast, dropLast_mem_listsUpTo v.2⟩
  rank v := k - v.1.length
  rank_lt u v h := by
    split_ifs at h with hv
    obtain rfl := Option.some.inj h
    have h1 := (mem_listsUpTo.1 v.2).1
    have h2 : 0 < v.1.length := List.length_pos_iff.2 fun e => hv (by rw [e]; rfl)
    show k - v.1.length < k - v.1.dropLast.length
    rw [List.length_dropLast]
    omega

/-- the parent of a list is the list that it extends by one label.

* `Λ`: the labels (implicit)
* `Lb`: the listed labels (implicit)
* `k`: the bound on the length (implicit)
* `hLb`: no label is listed twice
* `u`, `v`: the nodes

The result is `par v = some u ↔ ∃ o, v = u ++ [o]`. -/
theorem seqTree_par {Λ : Type} {Lb : List Λ} {k : ℕ} (hLb : Lb.Nodup) (u v : SeqNode Lb k) :
    (seqTree Lb k hLb).par v = some u ↔ ∃ o, v.1 = u.1 ++ [o] := by
  show (if v.1.isEmpty then none else some (⟨v.1.dropLast, _⟩ : SeqNode Lb k)) = some u ↔ _
  constructor
  · intro h
    split_ifs at h with hv
    obtain rfl := Option.some.inj h
    have hne : v.1 ≠ [] := fun e => hv (by rw [e]; rfl)
    exact ⟨v.1.getLast hne, (List.dropLast_append_getLast hne).symm⟩
  · rintro ⟨o, ho⟩
    have hv : ¬ v.1.isEmpty = true := by rw [ho]; simp
    rw [ite_eq_right hv]
    exact congrArg some (Subtype.ext (show v.1.dropLast = u.1 by rw [ho, List.dropLast_concat]))

/-- the aim probability `P(l) / P(l without its last label)` lies in `[0, 1]`.

* `Λ`: the labels (implicit)
* `Lb`: the listed labels (implicit)
* `k`: the bound on the length (implicit)
* `P`: the probability of each list (implicit)
* `hP0`: `P` is non-negative on the nodes
* `hP1`: it does not increase when a label is appended
* `v`: the node

The result is `0 ≤ P(v) / P(v.dropLast) ≤ 1`. -/
theorem seqTree_aim_mem {Λ : Type} {Lb : List Λ} {k : ℕ} {P : List Λ → ℝ}
    (hP0 : ∀ l ∈ listsUpTo Lb k, 0 ≤ P l)
    (hP1 : ∀ l o, l ++ [o] ∈ listsUpTo Lb k → P (l ++ [o]) ≤ P l) (v : SeqNode Lb k) :
    0 ≤ P v.1 / P v.1.dropLast ∧ P v.1 / P v.1.dropLast ≤ 1 := by
  have h1 := hP0 _ (dropLast_mem_listsUpTo v.2)
  refine ⟨div_nonneg (hP0 v.1 v.2) h1, ?_⟩
  by_cases hv : v.1 = []
  · rw [hv]
    exact div_self_le_one _
  · refine div_le_one_of_le₀ ?_ h1
    have e := List.dropLast_append_getLast hv
    have := hP1 v.1.dropLast (v.1.getLast hv) (by rw [e]; exact v.2)
    rwa [e] at this

/-- **the paths of the tree of lists have the probabilities `P`**: from a node `u`, with `j` labels
left, the sum of `F` over the paths is that over the lists that extend `u`.

* `j`: a natural number
* `u`: an element of `SeqNode Lb k`
* `Λ`: the labels (implicit)
* `A`: the values of `F` (implicit)
* `[AddCommMonoid A]`: they are added
* `Lb`: the listed labels (implicit)
* `k`: the bound on the length (implicit)
* `[DecidableEq (SeqNode Lb k)]`: nodes are compared
* `hLb`: no label is listed twice
* `h2`: for each listed label there is another one
* `P`: the probability of each list
* `hP0`: `P` is non-negative on the nodes
* `hP1`: it does not increase when a label is appended
* the number `j`, the node `u`, the hypothesis `|u| + j = k`, the function `F` and the hypothesis
  `F(i, 0) = 0`

The result is `Σ_{kp} F(|u| + kp.1, P(u) kp.2) = Σ_{|l| ≤ j} F(|u| + |l|, P(u ++ l))`, the first sum
over the paths from `u` in the tree model with the aim probability `P(v) / P(parent of v)`. -/
theorem sum_depthProbs_seqTree {Λ A : Type} [AddCommMonoid A] {Lb : List Λ} {k : ℕ}
    [DecidableEq (SeqNode Lb k)] (hLb : Lb.Nodup) (h2 : ∀ o ∈ Lb, ∃ o' ∈ Lb, o' ≠ o)
    (P : List Λ → ℝ)
    (hP0 : ∀ l ∈ listsUpTo Lb k, 0 ≤ P l)
    (hP1 : ∀ l o, l ++ [o] ∈ listsUpTo Lb k → P (l ++ [o]) ≤ P l) :
    ∀ (j : ℕ) (u : SeqNode Lb k), u.1.length + j = k → ∀ F : ℕ × ℝ → A, (∀ i, F (i, 0) = 0) →
      ((((seqTree Lb k hLb).treeModel fun v => P v.1 / P v.1.dropLast).depthProbs unitPolicy 0
        u).map fun kp => F (u.1.length + kp.1, P u.1 * kp.2)).sum =
        ((listsUpTo Lb j).map fun l => F (u.1.length + l.length, P (u.1 ++ l))).sum := by
  set T := seqTree Lb k hLb with hT
  set q : SeqNode Lb k → ℝ := fun v => P v.1 / P v.1.dropLast with hq
  have hq01 : ∀ v, 0 ≤ q v ∧ q v ≤ 1 := seqTree_aim_mem hP0 hP1
  have hM := FinTree.treeModel_wf (T := T) hq01
  have hπ : IsPolicy (T.treeModel q).robotMenu (unitPolicy (K := ℝ)) :=
    unitPolicy_isPolicy _ fun _ => rfl
  intro j
  induction j with
  | zero =>
    intro u hu F hF
    have hch : (T.treeModel q).children u = ∅ :=
      RoundModel.children_eq_empty_of_rank hM.form (by
        show k - u.1.length = 0
        omega)
    rw [RoundModel.depthProbs_eq hM.form, hch]
    simp [listsUpTo]
  | succ j ih =>
    intro u hu F hF
    -- appending a listed label gives a node
    have hmem : ∀ o ∈ Lb, u.1 ++ [o] ∈ listsUpTo Lb k := by
      intro o ho
      obtain ⟨-, hu2⟩ := mem_listsUpTo.1 u.2
      refine mem_listsUpTo.2 ⟨by rw [List.length_append, List.length_singleton]; omega, ?_⟩
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact hu2 x hx
      · exact List.mem_singleton.1 hx ▸ ho
    -- the aim probability of the child `u ++ [o]`, times `P u`
    have haim : ∀ v : SeqNode Lb k, T.par v = some u →
        P u.1 * (T.treeModel q).aimProb unitPolicy 0 u v = P v.1 := by
      intro v hv
      obtain ⟨o, ho⟩ := (seqTree_par hLb u v).1 hv
      have hoL : o ∈ Lb := (mem_listsUpTo.1 v.2).2 o (by rw [ho]; simp)
      obtain ⟨o', ho', hne⟩ := h2 o hoL
      rw [FinTree.treeModel_aimProb_of_sibling hπ 0 hv ⟨⟨u.1 ++ [o'], hmem o' ho'⟩,
        (seqTree_par hLb u _).2 ⟨o', rfl⟩, fun e => hne (by
          have := congrArg Subtype.val e
          rw [ho] at this
          simpa using this)⟩]
      have hd : v.1.dropLast = u.1 := by rw [ho, List.dropLast_concat]
      show P u.1 * (P v.1 / P v.1.dropLast) = P v.1
      rw [hd]
      by_cases h0 : P u.1 = 0
      · have h1 := hP0 v.1 v.2
        have h3 : P v.1 ≤ P u.1 := by
          have := hP1 u.1 o (by rw [← ho]; exact v.2)
          rwa [← ho] at this
        rw [h0, zero_mul]
        linarith
      · exact mul_div_cancel₀ _ h0
    -- one child
    have hchild : ∀ v ∈ (T.treeModel q).children u,
        (((T.treeModel q).depthProbs unitPolicy 0 v).map fun kp =>
          F (u.1.length + (kp.1 + 1),
            P u.1 * ((T.treeModel q).aimProb unitPolicy 0 u v * kp.2))).sum =
        ((listsUpTo Lb j).map fun l => F (u.1.length + (l.length + 1), P (v.1 ++ l))).sum := by
      intro v hv
      have hpar := FinTree.treeModel_isChild.1 (RoundModel.mem_children.1 hv)
      obtain ⟨o, ho⟩ := (seqTree_par hLb u v).1 hpar
      have hlen : v.1.length = u.1.length + 1 := by rw [ho]; simp
      have := ih v (by omega) F hF
      rw [hlen] at this
      refine Eq.trans (congrArg Multiset.sum (Multiset.map_congr rfl fun kp _ => ?_))
        (this.trans (congrArg List.sum (List.map_congr_left fun l _ => ?_)))
      · rw [← mul_assoc, haim v hpar]
        congr 2
        omega
      · congr 2
        omega
    have hflat : ∀ L : List Λ, ((L.flatMap fun o => (listsUpTo Lb j).map (o :: ·)).map
        fun l => F (u.1.length + l.length, P (u.1 ++ l))).sum =
        (L.map fun o => ((listsUpTo Lb j).map fun l =>
          F (u.1.length + (l.length + 1), P (u.1 ++ [o] ++ l))).sum).sum := by
      intro L
      induction L with
      | nil => rfl
      | cons o L ihL =>
        rw [List.flatMap_cons, List.map_append, List.sum_append, ihL, List.map_cons, List.sum_cons,
          List.map_map]
        refine congrArg (· + _) (congrArg List.sum (List.map_congr_left fun l _ => ?_))
        show F (u.1.length + (l.length + 1), P (u.1 ++ o :: l)) = _
        rw [List.append_assoc, List.singleton_append]
    show _ = (([] :: Lb.flatMap fun o => (listsUpTo Lb j).map (o :: ·)).map
      fun l => F (u.1.length + l.length, P (u.1 ++ l))).sum
    rw [List.map_cons, List.sum_cons, hflat, RoundModel.depthProbs_eq hM.form, Multiset.map_cons,
      Multiset.sum_cons, Multiset.map_bind, Multiset.sum_bind]
    refine congrArg₂ (· + ·) (by simp) ?_
    simp only [Multiset.map_map]
    refine (Finset.sum_congr rfl hchild).trans ?_
    classical
    rw [← List.sum_toFinset _ hLb]
    symm
    refine Finset.sum_bij (fun o ho => ⟨u.1 ++ [o], hmem o (List.mem_toFinset.1 ho)⟩) ?_ ?_ ?_ ?_
    · intro o ho
      exact RoundModel.mem_children.2 (FinTree.treeModel_isChild.2
        ((seqTree_par hLb u _).2 ⟨o, rfl⟩))
    · intro o _ o' _ e
      simpa using congrArg Subtype.val e
    · intro v hv
      obtain ⟨o, ho⟩ := (seqTree_par hLb u v).1
        (FinTree.treeModel_isChild.1 (RoundModel.mem_children.1 hv))
      exact ⟨o, List.mem_toFinset.2 ((mem_listsUpTo.1 v.2).2 o (by rw [ho]; simp)),
        Subtype.ext ho.symm⟩
    · intro o _
      rfl

end SafeAgents

import SafeAgents.Power.Axioms.CountTreeIndep

/-!
# Two-level tree models of the domain 𝒟₀, and the step law at an only successor

Tools for step J5 of `notes/phase-a-g-semimarkov.md`, Section 6 (the form of the count on the
domain 𝒟₀, `singletonTreeDomain`), and for the examples of its Section 4.5.

* **The step law at a successor** in a model of the Round domain: the weight of a successor is at
  most 1 (`RoundModel.stepLaw_toFinsupp_le_one`, `RoundModel.aimProb_le_one`), and 1 at an only
  successor (`RoundModel.stepLaw_toFinsupp_only`, `RoundModel.aimProb_only`); a state that is not
  terminal has a successor (`RoundModel.exists_isChild`).
* **Two-level trees** (`twoTree ι κ`): a root `none`, children `some (i, none)` for `i : ι`, and
  below each child the leaves `some (i, some j)` for `j : κ`; the labels `twoLab q r` (the aim
  probability `q i` of a child and `r i j` of a leaf); the model `twoModel ι κ q r`, which lies
  in 𝒟₀ (`twoModel_adm`).
* **Their pairs and goals**: the pairs of the successors at a leaf (`twoModel_childPairs_leaf`),
  at a child (`twoModel_childPairs_child`, `twoModel_childPairs_child_one`) and at the root
  (`twoModel_childPairs_root`, `twoModel_childPairs_root_one`), and the multiset of the depths
  and probabilities of the goals at a leaf, a child and the root (`twoModel_depthProbs_leaf`,
  `twoModel_depthProbs_child`, `twoModel_depthProbs_root`).

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

namespace FinDist

/-- the weight of a point is at most the total mass, for non-negative weights.

* `α`: the points (implicit)
* `[DecidableEq α]`: points are compared
* `d`: the weighted list (implicit)
* `hd`: the weights of `d` are non-negative
* `a`: the point

The result is `d.weight a ≤ d.mass`. -/
theorem weight_le_mass {α : Type} [DecidableEq α] {d : FinDist ℝ α} (hd : d.NonNeg) (a : α) :
    d.weight a ≤ d.mass := by
  rw [weight_eq_expect, mass_eq_expect]
  unfold expect
  refine List.sum_le_sum fun p hp => ?_
  have := hd p hp
  show p.2 • (if p.1 = a then (1 : ℝ) else 0) ≤ p.2 • (1 : ℝ)
  split_ifs <;> simp [this]

/-- the weight of a point is the total mass if every charged point is that point.

* `α`: the points (implicit)
* `[DecidableEq α]`: points are compared
* `d`: the weighted list
* `a`: the point (implicit)
* `ha`: every point that `d` charges is `a`

The result is `d.weight a = d.mass`. -/
theorem weight_eq_mass {α : Type} [DecidableEq α] (d : FinDist ℝ α) {a : α}
    (ha : ∀ b, d.Charges b → b = a) : d.weight a = d.mass := by
  rw [weight_eq_expect, mass_eq_expect]
  refine expect_congr _ _ _ fun p hp hp0 => ?_
  simp [ha p.1 ⟨p.2, hp, hp0⟩]

end FinDist

namespace RoundModel

/- `n`: the number of humans; `St`, `Ar`, `Ah`, `Γ`: the states, the robot's actions, the humans'
actions and the goal labels. -/
variable {n : ℕ} {St Ar Ah Γ : Type}

/-- the step law gives every state a weight of at most 1, at a state that is not terminal, for a
policy on the menus and a joint law in a model of the Round domain.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `IsChild` (implicit)
* `M`: the model (implicit)
* `hM`: `M.WF`
* `πr`: the robot's policy (implicit)
* `hπ`: `πr` is a policy on the robot's menus
* `ν`: the joint law of the humans (implicit)
* `hν`: `ν` is a joint law
* `s`: the state (implicit)
* `hs`: `s` is not terminal
* `c`: the next state

The result is `(M.stepLaw πr ν s).toFinsupp c ≤ 1`. -/
theorem stepLaw_toFinsupp_le_one {M : RoundModel n St Ar Ah Γ ℝ} (hM : M.WF)
    {πr : St → FinDist ℝ Ar} (hπ : IsPolicy M.robotMenu πr) {ν : St → FinDist ℝ (List Ah)}
    (hν : M.toRoundForm.IsJoint ν) {s : St} (hs : M.terminal s = false) (c : St) :
    (M.stepLaw πr ν s).toFinsupp c ≤ 1 := by
  classical
  have hP := stepLaw_isProb hM hπ hν hs
  rw [FinDist.toFinsupp_apply, ← hP.2]
  exact FinDist.weight_le_mass hP.1 c

/-- the step law gives an only successor the weight 1, at a state that is not terminal, for a
policy on the menus and a joint law in a model of the Round domain.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `IsChild` (implicit)
* `M`: the model (implicit)
* `hM`: `M.WF`
* `πr`: the robot's policy (implicit)
* `hπ`: `πr` is a policy on the robot's menus
* `ν`: the joint law of the humans (implicit)
* `hν`: `ν` is a joint law
* `s`: the state (implicit)
* `hs`: `s` is not terminal
* `c`: the successor (implicit)
* `honly`: every successor of `s` is `c`

The result is `(M.stepLaw πr ν s).toFinsupp c = 1`. -/
theorem stepLaw_toFinsupp_only {M : RoundModel n St Ar Ah Γ ℝ} (hM : M.WF)
    {πr : St → FinDist ℝ Ar} (hπ : IsPolicy M.robotMenu πr) {ν : St → FinDist ℝ (List Ah)}
    (hν : M.toRoundForm.IsJoint ν) {s : St} (hs : M.terminal s = false) {c : St}
    (honly : ∀ c', M.IsChild s c' → c' = c) : (M.stepLaw πr ν s).toFinsupp c = 1 := by
  classical
  have hP := stepLaw_isProb hM hπ hν hs
  rw [FinDist.toFinsupp_apply, ← hP.2]
  exact FinDist.weight_eq_mass _ fun b hb => honly b (isChild_of_stepLaw hπ hν hs hb)

/-- **a state that is not terminal has a successor**, for a policy on the menus in a model of
the Round domain.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `IsChild` (implicit)
* `M`: the model (implicit)
* `hM`: `M.WF`
* `πr`: the robot's policy (implicit)
* `hπ`: `πr` is a policy on the robot's menus
* `s`: the state (implicit)
* `hs`: `s` is not terminal

The result is `∃ c, M.IsChild s c`. -/
theorem exists_isChild {M : RoundModel n St Ar Ah Γ ℝ} (hM : M.WF) {πr : St → FinDist ℝ Ar}
    (hπ : IsPolicy M.robotMenu πr) {s : St} (hs : M.terminal s = false) : ∃ c, M.IsChild s c := by
  have hP := stepLaw_isProb hM hπ hM.joint_joint hs
  by_contra hno
  push Not at hno
  have h0 : (M.stepLaw πr M.joint s).mass = 0 := by
    unfold FinDist.mass
    refine List.sum_eq_zero fun w hw => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hw
    by_contra hp0
    exact hno p.1 (isChild_of_stepLaw hπ hM.joint_joint hs ⟨p.2, hp, hp0⟩)
  rw [hP.2] at h0
  exact one_ne_zero h0

/-- **the aim probability is at most 1**, at a state that is not terminal, for a policy on the
menus in a model of the Round domain.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `IsChild` (implicit)
* `M`: the model (implicit)
* `hM`: `M.WF`
* `πr`: the robot's policy (implicit)
* `hπ`: `πr` is a policy on the robot's menus
* `h`: the human (implicit)
* `s`, `c`: the state and the next state (implicit)
* `hs`: `s` is not terminal

The result is `M.aimProb πr h s c ≤ 1`. -/
theorem aimProb_le_one {M : RoundModel n St Ar Ah Γ ℝ} (hM : M.WF) {πr : St → FinDist ℝ Ar}
    (hπ : IsPolicy M.robotMenu πr) {h : Fin n} {s c : St} (hs : M.terminal s = false) :
    M.aimProb πr h s c ≤ 1 := by
  unfold aimProb
  split_ifs with hg
  · exact stepLaw_toFinsupp_le_one hM hπ (hM.cond_joint h _ hg.choose_spec.1) hs c
  · exact zero_le_one

/-- **the aim probability of an only successor is 1**, for a policy on the menus in a model of
the Round domain with singleton goals.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `IsChild` (implicit)
* `M`: the model (implicit)
* `hM`: `M.WF`
* `hS`: `M.SingletonGoals`
* `πr`: the robot's policy (implicit)
* `hπ`: `πr` is a policy on the robot's menus
* `h`: the human (implicit)
* `s`, `c`: the state and its successor (implicit)
* `hc`: `M.IsChild s c`
* `honly`: every successor of `s` is `c`

The result is `M.aimProb πr h s c = 1`. -/
theorem aimProb_only {M : RoundModel n St Ar Ah Γ ℝ} (hM : M.WF) (hS : M.SingletonGoals)
    {πr : St → FinDist ℝ Ar} (hπ : IsPolicy M.robotMenu πr) {h : Fin n} {s c : St}
    (hc : M.IsChild s c) (honly : ∀ c', M.IsChild s c' → c' = c) : M.aimProb πr h s c = 1 := by
  obtain ⟨g, ⟨hg, hgc⟩, -⟩ := (hS h).2 c
  rw [aimProb_eq hS hg hgc]
  exact stepLaw_toFinsupp_only hM hπ (hM.cond_joint h g hg) hc.1 honly

end RoundModel

/-! ### Two-level trees -/

section TwoTree

/- `ι`: the children of the root; `κ`: the leaves below each child. -/
variable (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- the parent map of a two-level tree: the root `none` has none, a child `some (i, none)` has the
root, a leaf `some (i, some j)` has the child `some (i, none)`.

* `ι`: the children of the root
* `κ`: the leaves below each child
* `v`: the state

The result is the parent of `v`, if any. -/
def twoPar : Option (ι × Option κ) → Option (Option (ι × Option κ))
  | none => none
  | some (_, none) => some none
  | some (i, some _) => some (some (i, none))

/-- the rank of a two-level tree: 2 at the root, 1 at a child, 0 at a leaf.

* `ι`: the children of the root
* `κ`: the leaves below each child
* `v`: the state

The result is a natural number. -/
def twoRank : Option (ι × Option κ) → ℕ
  | none => 2
  | some (_, none) => 1
  | some (_, some _) => 0

/-- **The two-level tree**: a root `none`, below it the children `some (i, none)`, `i : ι`, and
below each child the leaves `some (i, some j)`, `j : κ`.

* `ι`: the children of the root
* `κ`: the leaves below each child
* `[Fintype ι]`, `[DecidableEq ι]`, `[Fintype κ]`, `[DecidableEq κ]`: both are finite, with
  decidable equality

The result is a `FinTree` on `Option (ι × Option κ)`. -/
noncomputable def twoTree : FinTree (Option (ι × Option κ)) where
  all := Finset.univ.toList
  all_nodup := Finset.nodup_toList _
  mem_all s := Finset.mem_toList.2 (Finset.mem_univ s)
  par := twoPar ι κ
  rank := twoRank ι κ
  rank_lt := by
    rintro u (_ | ⟨i, _ | j⟩) h <;> simp only [twoPar, Option.some.injEq, reduceCtorEq] at h <;>
      subst h <;> simp [twoRank]

/-- **The labels of a two-level tree**: `q i` at the child `i`, `r i j` at the leaf `(i, j)`, 0
at the root.

* `ι`: the children of the root
* `κ`: the leaves below each child
* `q`: the aim probabilities of the children
* `r`: the aim probabilities of the leaves
* `v`: the state

The result is the label of `v`. -/
def twoLab (q : ι → ℝ) (r : ι → κ → ℝ) : Option (ι × Option κ) → ℝ
  | none => 0
  | some (i, none) => q i
  | some (i, some j) => r i j

/-- **The two-level tree model** with the aim probabilities `q` of the children and `r` of the
leaves (`FinTree.treeModel`).

* `ι`: the children of the root
* `κ`: the leaves below each child
* `[Fintype ι]`, `[DecidableEq ι]`, `[Fintype κ]`, `[DecidableEq κ]`: both are finite, with
  decidable equality
* `q`: the aim probabilities of the children
* `r`: the aim probabilities of the leaves

The result is a model of the Round domain over ℝ with one human. -/
noncomputable def twoModel (q : ι → ℝ) (r : ι → κ → ℝ) :
    RoundModel 1 (Option (ι × Option κ)) Unit (TreeAct (Option (ι × Option κ)))
      (Option (ι × Option κ)) ℝ :=
  (twoTree ι κ).treeModel (twoLab ι κ q r)

variable {ι κ}

/-- the children of a state of a two-level tree, as a multiset: the states whose parent it is.

* `ι`, `κ`: as in `twoTree` (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`, `[Fintype κ]`, `[DecidableEq κ]`: as in `twoTree`
* `u`: the state

The result is the equation of the multiset of `(twoTree ι κ).kids u` with a filter of `univ`. -/
theorem twoTree_kids_coe (u : Option (ι × Option κ)) :
    ((twoTree ι κ).kids u : Multiset (Option (ι × Option κ))) =
      (Finset.univ.filter fun v => twoPar ι κ v = some u).val := by
  rw [FinTree.kids, ← Multiset.filter_coe]
  change Multiset.filter _
    (Multiset.ofList (Finset.univ : Finset (Option (ι × Option κ))).toList) = _
  rw [Finset.coe_toList, Finset.filter_val]
  rfl

/-- the children of the root of a two-level tree are the states `some (i, none)`.

* `ι`, `κ`: as in `twoTree` (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`, `[Fintype κ]`, `[DecidableEq κ]`: as in `twoTree`

The result is the multiset of the children of `none`. -/
theorem twoTree_kids_root :
    ((twoTree ι κ).kids none : Multiset (Option (ι × Option κ))) =
      (Finset.univ : Finset ι).val.map fun i => some (i, none) := by
  rw [twoTree_kids_coe]
  have : (Finset.univ.filter fun v => twoPar ι κ v = some none) =
      (Finset.univ : Finset ι).map ⟨fun i => some (i, none), fun a b h => by simpa using h⟩ := by
    ext v
    constructor
    · intro hv
      rw [Finset.mem_filter] at hv
      rcases v with _ | ⟨i, _ | j⟩
      · simp [twoPar] at hv
      · exact Finset.mem_map.2 ⟨i, Finset.mem_univ _, rfl⟩
      · simp [twoPar] at hv
    · intro hv
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hv
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
  rw [this, Finset.map_val]
  rfl

/-- the children of the child `i` of a two-level tree are the leaves `some (i, some j)`.

* `ι`, `κ`: as in `twoTree` (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`, `[Fintype κ]`, `[DecidableEq κ]`: as in `twoTree`
* `i`: the child

The result is the multiset of the children of `some (i, none)`. -/
theorem twoTree_kids_child (i : ι) :
    ((twoTree ι κ).kids (some (i, none)) : Multiset (Option (ι × Option κ))) =
      (Finset.univ : Finset κ).val.map fun j => some (i, some j) := by
  rw [twoTree_kids_coe]
  have : (Finset.univ.filter fun v => twoPar ι κ v = some (some (i, none))) =
      (Finset.univ : Finset κ).map ⟨fun j => some (i, some j), fun a b h => by simpa using h⟩ := by
    ext v
    constructor
    · intro hv
      rw [Finset.mem_filter] at hv
      rcases v with _ | ⟨i', _ | j⟩
      · simp [twoPar] at hv
      · simp [twoPar] at hv
      · simp only [twoPar, Option.some.injEq, Prod.mk.injEq, and_true] at hv
        obtain ⟨-, rfl⟩ := hv
        exact Finset.mem_map.2 ⟨j, Finset.mem_univ _, rfl⟩
    · intro hv
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hv
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
  rw [this, Finset.map_val]
  rfl

/-- a leaf of a two-level tree has no children.

* `ι`, `κ`: as in `twoTree` (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`, `[Fintype κ]`, `[DecidableEq κ]`: as in `twoTree`
* `i`, `j`: the leaf

The result is that the multiset of the children of `some (i, some j)` is empty. -/
theorem twoTree_kids_leaf (i : ι) (j : κ) :
    ((twoTree ι κ).kids (some (i, some j)) : Multiset (Option (ι × Option κ))) = 0 := by
  rw [twoTree_kids_coe, Finset.val_eq_zero, Finset.filter_eq_empty_iff]
  rintro (_ | ⟨i', _ | j'⟩) - <;> simp [twoPar]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- the labels of a two-level tree lie in `[0, 1]` if the aim probabilities do.

* `ι`, `κ`: as in `twoTree` (implicit)
* `q`: the aim probabilities of the children (implicit)
* `r`: the aim probabilities of the leaves (implicit)
* `hq`: `0 ≤ q i ≤ 1` for every `i`
* `hr`: `0 ≤ r i j ≤ 1` for every `i`, `j`
* `v`: the state

The result is `0 ≤ twoLab ι κ q r v ∧ twoLab ι κ q r v ≤ 1`. -/
theorem twoLab_mem {q : ι → ℝ} {r : ι → κ → ℝ} (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (hr : ∀ i j, 0 ≤ r i j ∧ r i j ≤ 1) :
    ∀ v, 0 ≤ twoLab ι κ q r v ∧ twoLab ι κ q r v ≤ 1
  | none => ⟨le_rfl, zero_le_one⟩
  | some (i, none) => hq i
  | some (i, some j) => hr i j

/-- **the two-level tree model lies in 𝒟₀**, under `unitPolicy`, for aim probabilities in
`[0, 1]`.

* `ι`, `κ`: as in `twoTree` (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`, `[Fintype κ]`, `[DecidableEq κ]`: as in `twoTree`
* `q`: the aim probabilities of the children (implicit)
* `r`: the aim probabilities of the leaves (implicit)
* `hq`: `0 ≤ q i ≤ 1` for every `i`
* `hr`: `0 ≤ r i j ≤ 1` for every `i`, `j`

The result is `Adm singletonTreeDomain (twoModel ι κ q r) unitPolicy`. -/
theorem twoModel_adm {q : ι → ℝ} {r : ι → κ → ℝ} (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (hr : ∀ i j, 0 ≤ r i j ∧ r i j ≤ 1) :
    Adm singletonTreeDomain (twoModel ι κ q r) unitPolicy :=
  ⟨FinTree.treeModel_singletonTree (twoLab_mem hq hr), unitPolicy_isPolicy _ fun _ => rfl⟩

/-- `unitPolicy` is a policy of a two-level tree model.

* `ι`, `κ`: as in `twoTree` (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`, `[Fintype κ]`, `[DecidableEq κ]`: as in `twoTree`
* `q`: the aim probabilities of the children (implicit)
* `r`: the aim probabilities of the leaves (implicit)

The result is `IsPolicy (twoModel ι κ q r).robotMenu unitPolicy`. -/
theorem twoModel_policy {q : ι → ℝ} {r : ι → κ → ℝ} :
    IsPolicy (twoModel ι κ q r).robotMenu (unitPolicy (K := ℝ)) :=
  unitPolicy_isPolicy _ fun _ => rfl

/-- the aim probability of a child of the root with a sibling is its label.

* `ι`, `κ`: as in `twoTree` (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`, `[Fintype κ]`, `[DecidableEq κ]`: as in `twoTree`
* `[Nontrivial ι]`: the root has at least two children
* `q`: the aim probabilities of the children (implicit)
* `r`: the aim probabilities of the leaves (implicit)
* `i`: the child

The result is `(twoModel ι κ q r).aimProb unitPolicy 0 none (some (i, none)) = q i`. -/
theorem twoModel_aimProb_root [Nontrivial ι] {q : ι → ℝ} {r : ι → κ → ℝ} (i : ι) :
    (twoModel ι κ q r).aimProb unitPolicy 0 none (some (i, none)) = q i := by
  obtain ⟨i', hi'⟩ := exists_ne i
  exact FinTree.treeModel_aimProb_of_sibling twoModel_policy 0 rfl
    ⟨some (i', none), rfl, by simpa using hi'⟩

/-- the aim probability of an only child of the root is 1.

* `ι`, `κ`: as in `twoTree` (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`, `[Fintype κ]`, `[DecidableEq κ]`: as in `twoTree`
* `[Subsingleton ι]`: the root has at most one child
* `q`: the aim probabilities of the children (implicit)
* `r`: the aim probabilities of the leaves (implicit)
* `i`: the child

The result is `(twoModel ι κ q r).aimProb unitPolicy 0 none (some (i, none)) = 1`. -/
theorem twoModel_aimProb_root_one [Subsingleton ι] {q : ι → ℝ} {r : ι → κ → ℝ} (i : ι) :
    (twoModel ι κ q r).aimProb unitPolicy 0 none (some (i, none)) = 1 := by
  refine FinTree.treeModel_aimProb_of_only twoModel_policy 0 rfl fun v hv => ?_
  rcases v with _ | ⟨i', _ | j⟩
  · cases hv
  · rw [Subsingleton.elim i' i]
  · cases hv

/-- the aim probability of a leaf with a sibling is its label.

* `ι`, `κ`: as in `twoTree` (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`, `[Fintype κ]`, `[DecidableEq κ]`: as in `twoTree`
* `[Nontrivial κ]`: every child has at least two leaves
* `q`: the aim probabilities of the children (implicit)
* `r`: the aim probabilities of the leaves (implicit)
* `i`, `j`: the leaf

The result is `(twoModel ι κ q r).aimProb unitPolicy 0 (some (i, none)) (some (i, some j)) =
r i j`. -/
theorem twoModel_aimProb_child [Nontrivial κ] {q : ι → ℝ} {r : ι → κ → ℝ} (i : ι) (j : κ) :
    (twoModel ι κ q r).aimProb unitPolicy 0 (some (i, none)) (some (i, some j)) = r i j := by
  obtain ⟨j', hj'⟩ := exists_ne j
  exact FinTree.treeModel_aimProb_of_sibling twoModel_policy 0 rfl
    ⟨some (i, some j'), rfl, by simpa using hj'⟩

/-- the aim probability of an only leaf is 1.

* `ι`, `κ`: as in `twoTree` (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`, `[Fintype κ]`, `[DecidableEq κ]`: as in `twoTree`
* `[Subsingleton κ]`: every child has at most one leaf
* `q`: the aim probabilities of the children (implicit)
* `r`: the aim probabilities of the leaves (implicit)
* `i`, `j`: the leaf

The result is `(twoModel ι κ q r).aimProb unitPolicy 0 (some (i, none)) (some (i, some j)) =
1`. -/
theorem twoModel_aimProb_child_one [Subsingleton κ] {q : ι → ℝ} {r : ι → κ → ℝ} (i : ι)
    (j : κ) :
    (twoModel ι κ q r).aimProb unitPolicy 0 (some (i, none)) (some (i, some j)) = 1 := by
  refine FinTree.treeModel_aimProb_of_only twoModel_policy 0 rfl fun v hv => ?_
  rcases v with _ | ⟨i', _ | j'⟩
  · cases hv
  · cases hv
  · simp only [twoTree, twoPar, Option.some.injEq, Prod.mk.injEq, and_true] at hv
    rw [hv, Subsingleton.elim j' j]

/-- the pairs of the successors at a leaf of a two-level tree model: none.

* `V`: the count
* `ι`, `κ`: as in `twoTree` (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`, `[Fintype κ]`, `[DecidableEq κ]`: as in `twoTree`
* `q`: the aim probabilities of the children
* `r`: the aim probabilities of the leaves
* `i`, `j`: the leaf

The result is `childPairs V (twoModel ι κ q r) unitPolicy 0 (some (i, some j)) = 0`. -/
theorem twoModel_childPairs_leaf (V : RoundCountObject ℝ) (q : ι → ℝ) (r : ι → κ → ℝ) (i : ι)
    (j : κ) : childPairs V (twoModel ι κ q r) unitPolicy 0 (some (i, some j)) = 0 := by
  rw [twoModel, treeModel_childPairs, twoTree_kids_leaf, Multiset.map_zero]

/-- the pairs of the successors at a child of a two-level tree model whose leaves have siblings:
`(r i j, V(leaf))`.

* `V`: the count
* `ι`, `κ`: as in `twoTree` (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`, `[Fintype κ]`, `[DecidableEq κ]`: as in `twoTree`
* `[Nontrivial κ]`: every child has at least two leaves
* `q`: the aim probabilities of the children
* `r`: the aim probabilities of the leaves
* `i`: the child

The result is the multiset of the pairs `(r i j, V(some (i, some j)))` over `j`. -/
theorem twoModel_childPairs_child [Nontrivial κ] (V : RoundCountObject ℝ) (q : ι → ℝ)
    (r : ι → κ → ℝ) (i : ι) :
    childPairs V (twoModel ι κ q r) unitPolicy 0 (some (i, none)) =
      (Finset.univ : Finset κ).val.map fun j =>
        (r i j, V.val (twoModel ι κ q r) unitPolicy 0 (some (i, some j))) := by
  rw [twoModel, treeModel_childPairs, twoTree_kids_child, Multiset.map_map]
  refine Multiset.map_congr rfl fun j _ => ?_
  simp only [Function.comp_apply]
  rw [← twoModel, twoModel_aimProb_child]

/-- the pairs of the successors at a child of a two-level tree model with one leaf per child:
`(1, V(leaf))`.

* `V`: the count
* `ι`, `κ`: as in `twoTree` (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`, `[Fintype κ]`, `[DecidableEq κ]`: as in `twoTree`
* `[Subsingleton κ]`: every child has at most one leaf
* `q`: the aim probabilities of the children
* `r`: the aim probabilities of the leaves
* `i`: the child

The result is the multiset of the pairs `(1, V(some (i, some j)))` over `j`. -/
theorem twoModel_childPairs_child_one [Subsingleton κ] (V : RoundCountObject ℝ) (q : ι → ℝ)
    (r : ι → κ → ℝ) (i : ι) :
    childPairs V (twoModel ι κ q r) unitPolicy 0 (some (i, none)) =
      (Finset.univ : Finset κ).val.map fun j =>
        (1, V.val (twoModel ι κ q r) unitPolicy 0 (some (i, some j))) := by
  rw [twoModel, treeModel_childPairs, twoTree_kids_child, Multiset.map_map]
  refine Multiset.map_congr rfl fun j _ => ?_
  simp only [Function.comp_apply]
  rw [← twoModel, twoModel_aimProb_child_one]

/-- the pairs of the successors at the root of a two-level tree model with at least two
children: `(q i, V(child i))`.

* `V`: the count
* `ι`, `κ`: as in `twoTree` (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`, `[Fintype κ]`, `[DecidableEq κ]`: as in `twoTree`
* `[Nontrivial ι]`: the root has at least two children
* `q`: the aim probabilities of the children
* `r`: the aim probabilities of the leaves

The result is the multiset of the pairs `(q i, V(some (i, none)))` over `i`. -/
theorem twoModel_childPairs_root [Nontrivial ι] (V : RoundCountObject ℝ) (q : ι → ℝ)
    (r : ι → κ → ℝ) :
    childPairs V (twoModel ι κ q r) unitPolicy 0 none =
      (Finset.univ : Finset ι).val.map fun i =>
        (q i, V.val (twoModel ι κ q r) unitPolicy 0 (some (i, none))) := by
  rw [twoModel, treeModel_childPairs, twoTree_kids_root, Multiset.map_map]
  refine Multiset.map_congr rfl fun i _ => ?_
  simp only [Function.comp_apply]
  rw [← twoModel, twoModel_aimProb_root]

/-- the pairs of the successors at the root of a two-level tree model with one child:
`(1, V(child i))`.

* `V`: the count
* `ι`, `κ`: as in `twoTree` (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`, `[Fintype κ]`, `[DecidableEq κ]`: as in `twoTree`
* `[Subsingleton ι]`: the root has at most one child
* `q`: the aim probabilities of the children
* `r`: the aim probabilities of the leaves

The result is the multiset of the pairs `(1, V(some (i, none)))` over `i`. -/
theorem twoModel_childPairs_root_one [Subsingleton ι] (V : RoundCountObject ℝ) (q : ι → ℝ)
    (r : ι → κ → ℝ) :
    childPairs V (twoModel ι κ q r) unitPolicy 0 none =
      (Finset.univ : Finset ι).val.map fun i =>
        (1, V.val (twoModel ι κ q r) unitPolicy 0 (some (i, none))) := by
  rw [twoModel, treeModel_childPairs, twoTree_kids_root, Multiset.map_map]
  refine Multiset.map_congr rfl fun i _ => ?_
  simp only [Function.comp_apply]
  rw [← twoModel, twoModel_aimProb_root_one]

/-- the successors of a state of a two-level tree model are its children in the tree.

* `ι`, `κ`: as in `twoTree` (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`, `[Fintype κ]`, `[DecidableEq κ]`: as in `twoTree`
* `q`: the aim probabilities of the children
* `r`: the aim probabilities of the leaves
* `x`: the state

The result is `((twoModel ι κ q r).children x).val = (twoTree ι κ).kids x`. -/
theorem twoModel_children_val (q : ι → ℝ) (r : ι → κ → ℝ) (x : Option (ι × Option κ)) :
    ((twoModel ι κ q r).children x).val =
      ((twoTree ι κ).kids x : Multiset (Option (ι × Option κ))) :=
  FinTree.treeModel_children_val x

/-- **the goals at a leaf of a two-level tree model**: `(0, 1)` alone.

* `ι`, `κ`: as in `twoTree` (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`, `[Fintype κ]`, `[DecidableEq κ]`: as in `twoTree`
* `q`: the aim probabilities of the children (implicit)
* `r`: the aim probabilities of the leaves (implicit)
* `hq`: `0 ≤ q i ≤ 1` for every `i`
* `hr`: `0 ≤ r i j ≤ 1` for every `i`, `j`
* `i`, `j`: the leaf

The result is `(twoModel ι κ q r).depthProbs unitPolicy 0 (some (i, some j)) = (0, 1) ::ₘ 0`. -/
theorem twoModel_depthProbs_leaf {q : ι → ℝ} {r : ι → κ → ℝ} (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (hr : ∀ i j, 0 ≤ r i j ∧ r i j ≤ 1) (i : ι) (j : κ) :
    (twoModel ι κ q r).depthProbs unitPolicy 0 (some (i, some j)) = (0, 1) ::ₘ 0 := by
  have hW : (twoModel ι κ q r).toRoundForm.WF := (FinTree.treeModel_wf (twoLab_mem hq hr)).form
  rw [RoundModel.depthProbs_eq hW, twoModel_children_val, twoTree_kids_leaf, Multiset.zero_bind]

/-- **the goals at a child of a two-level tree model** whose leaves have siblings: `(0, 1)` and
`(1, r i j)`.

* `ι`, `κ`: as in `twoTree` (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`, `[Fintype κ]`, `[DecidableEq κ]`: as in `twoTree`
* `[Nontrivial κ]`: every child has at least two leaves
* `q`: the aim probabilities of the children (implicit)
* `r`: the aim probabilities of the leaves (implicit)
* `hq`: `0 ≤ q i ≤ 1` for every `i`
* `hr`: `0 ≤ r i j ≤ 1` for every `i`, `j`
* `i`: the child

The result is `(twoModel ι κ q r).depthProbs unitPolicy 0 (some (i, none)) =
(0, 1) ::ₘ univ.val.map fun j => (1, r i j)`. -/
theorem twoModel_depthProbs_child [Nontrivial κ] {q : ι → ℝ} {r : ι → κ → ℝ}
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (hr : ∀ i j, 0 ≤ r i j ∧ r i j ≤ 1) (i : ι) :
    (twoModel ι κ q r).depthProbs unitPolicy 0 (some (i, none)) =
      (0, 1) ::ₘ (Finset.univ : Finset κ).val.map fun j => (1, r i j) := by
  have hW : (twoModel ι κ q r).toRoundForm.WF := (FinTree.treeModel_wf (twoLab_mem hq hr)).form
  rw [RoundModel.depthProbs_eq hW, twoModel_children_val, twoTree_kids_child,
    Multiset.bind_map, ← Multiset.bind_singleton]
  congr 1
  refine Multiset.bind_congr fun j _ => ?_
  rw [twoModel_depthProbs_leaf hq hr, twoModel_aimProb_child]
  simp

/-- **the goals at the root of a two-level tree model**, with depths and probabilities, when the
root has at least two children and every child at least two leaves: `(0, 1)`, `(1, q i)` and
`(2, q i r i j)`.

* `ι`, `κ`: as in `twoTree` (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`, `[Fintype κ]`, `[DecidableEq κ]`: as in `twoTree`
* `[Nontrivial ι]`: the root has at least two children
* `[Nontrivial κ]`: every child has at least two leaves
* `q`: the aim probabilities of the children (implicit)
* `r`: the aim probabilities of the leaves (implicit)
* `hq`: `0 ≤ q i ≤ 1` for every `i`
* `hr`: `0 ≤ r i j ≤ 1` for every `i`, `j`

The result is the equation of `(twoModel ι κ q r).depthProbs unitPolicy 0 none`. -/
theorem twoModel_depthProbs_root [Nontrivial ι] [Nontrivial κ] {q : ι → ℝ} {r : ι → κ → ℝ}
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (hr : ∀ i j, 0 ≤ r i j ∧ r i j ≤ 1) :
    (twoModel ι κ q r).depthProbs unitPolicy 0 none = (0, 1) ::ₘ
      (Finset.univ : Finset ι).val.bind fun i =>
        (1, q i) ::ₘ (Finset.univ : Finset κ).val.map fun j => (2, q i * r i j) := by
  have hW : (twoModel ι κ q r).toRoundForm.WF := (FinTree.treeModel_wf (twoLab_mem hq hr)).form
  rw [RoundModel.depthProbs_eq hW, twoModel_children_val, twoTree_kids_root, Multiset.bind_map]
  congr 1
  refine Multiset.bind_congr fun i _ => ?_
  rw [twoModel_depthProbs_child hq hr, twoModel_aimProb_root, Multiset.map_cons,
    Multiset.map_map]
  simp

end TwoTree

end SafeAgents


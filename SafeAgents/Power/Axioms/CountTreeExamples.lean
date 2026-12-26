import SafeAgents.Power.Axioms.CountTreeFirst
import SafeAgents.Models.Domains.Operations

/-!
# The examples of independence on 𝒟₀

Step J7 of `notes/phase-a-g-semimarkov.md`, Section 6: the examples of the note's Section 4.5 on
the domain `singletonTreeDomain`, in the readings of `SafeAgents/Power/Axioms/CountTree.lean`.

* `CountSquareIndep` (`countSquareIndep`): the count with the local rule `q² + q (x − 1)` meets
  (CN0) to (CN4) and fails (CN5); moved verbatim from `Trial/Power/CountTree.lean`, with
  `squareCount`.
* `CountMixIndep` (`countMixIndep`): the count `1 + ∑_g a^(k_g) (p_g + p_g²)/2` meets (CN0) and
  (CN5) and fails (CN1); moved verbatim, with `mixCount`.
* `CountMixIndepNote` (`not_countMixIndepNote`): the note's claim that it also meets (CN2), (CN3)
  and continuity is false in these readings, since (CN0) and (CN2) give (CN1)
  (`axiomCN1_of_CN2`).
* `CountProdShort` (`countProdShort`): the product of two chains `0 → 1` lies in 𝒟₀ and N2 is
  `1 + a^ζ` there and at each factor (the note's Section 4.6); moved verbatim, with `stepTree`.
* **A reading of (CN2) on the children of one model** (`AxiomCN2Cut`, beside `AxiomCN2`): the
  children of a state of a tree model are split in two, and each part is cut off in turn
  (`FinTree.cutAt`), and `CountMixIndepCut` (`countMixIndepCut`): `mixCount a` meets (CN0), (CN2)
  in this reading and (CN5), and fails (CN1) (`mixCount_cn2Cut`, with `depthProbs_cutAt`).
* Tools: the count of a two-level tree model under a local rule (`twoModel_val_localRule`); the
  successors and the singleton goals of a product (`RoundModel.prod_isChild`,
  `RoundModel.prod_singletonGoals`); Assumption T where every state has at most one successor
  (`RoundModel.assumptionT_of_only`).

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

/-- the domain 𝒟₀ of the bridge G0 (`singletonTreeDomain`). -/
local notation "𝒟₀" => singletonTreeDomain

/-- **the count at the root of a two-level tree model under a local rule**:
`1 + ∑_i G(q i, 1 + ∑_j G(r i j, 1))`, when the root has at least two children and every child at
least two leaves.

* `V`: the count (implicit)
* `G`: the term of a successor (implicit)
* `hV`: `CountLocalRule V 𝒟₀ G`
* `ι`, `κ`: the children of the root and the leaves below each child (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`, `[Fintype κ]`, `[DecidableEq κ]`: as in `twoTree`
* `[Nontrivial ι]`, `[Nontrivial κ]`: at least two of each
* `q`: the aim probabilities of the children (implicit)
* `r`: the aim probabilities of the leaves (implicit)
* `hq`: `0 ≤ q i ≤ 1` for every `i`
* `hr`: `0 ≤ r i j ≤ 1` for every `i`, `j`

The result is `V.val (twoModel ι κ q r) unitPolicy 0 none = 1 + ∑ i, G (q i) (1 + ∑ j, G (r i j)
1)`. -/
theorem twoModel_val_localRule {V : RoundCountObject ℝ} {G : ℝ → ℝ → ℝ}
    (hV : CountLocalRule V 𝒟₀ G) {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [Nontrivial ι] [Nontrivial κ] {q : ι → ℝ} {r : ι → κ → ℝ}
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (hr : ∀ i j, 0 ≤ r i j ∧ r i j ≤ 1) :
    V.val (twoModel ι κ q r) unitPolicy 0 none = 1 + ∑ i, G (q i) (1 + ∑ j, G (r i j) 1) := by
  have hA := twoModel_adm hq hr
  have hleaf : ∀ i j, V.val (twoModel ι κ q r) unitPolicy 0 (some (i, some j)) = 1 := by
    intro i j
    have := (hV _ _ (countRecAt_self hA 0 (some (i, some j)))).2
    rw [twoModel_childPairs_leaf] at this
    simpa using this
  have hchild : ∀ i, V.val (twoModel ι κ q r) unitPolicy 0 (some (i, none)) =
      1 + ∑ j, G (r i j) 1 := by
    intro i
    have := (hV _ _ (countRecAt_self hA 0 (some (i, none)))).2
    rw [twoModel_childPairs_child, Multiset.map_map, Finset.sum_map_val] at this
    rw [this]
    simp only [Function.comp_apply, hleaf]
  have := (hV _ _ (countRecAt_self hA 0 none)).2
  rw [twoModel_childPairs_root, Multiset.map_map, Finset.sum_map_val] at this
  rw [this]
  simp only [Function.comp_apply, hchild]

/-! ### (CN5) is independent -/

/-- the count with the local rule `G(q, v) = q² + q (v − 1)`: `V(s) = 1 + ∑_c G(q_c, V(c))`.

The result is the count object. -/
noncomputable def squareCount : RoundCountObject ℝ where
  val M πr h s := M.treeVal πr h (fun m => 1 + (m.map fun p => p.1 ^ 2 + p.1 * (p.2 - 1)).sum) s

section Square

variable {n : ℕ} {St Ar Ah Γ : Type}

/-- **the recursion of `squareCount`**, in a model with the laws of the form.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the sizes and types of the model (implicit)
* `M`: the model (implicit)
* `hM`: the laws of the form of `M`
* `πr`: the robot's policy
* `h`: the human
* `s`: the state

The result is `squareCount.val M πr h s = 1 + ∑ (q² + q (x − 1))` over the pairs of the
successors. -/
theorem squareCount_val {M : RoundModel n St Ar Ah Γ ℝ} (hM : M.toRoundForm.WF)
    (πr : St → FinDist ℝ Ar) (h : Fin n) (s : St) :
    squareCount.val M πr h s =
      1 + ((childPairs squareCount M πr h s).map fun p => p.1 ^ 2 + p.1 * (p.2 - 1)).sum :=
  RoundModel.treeVal_eq hM πr h _ s

/-- `squareCount` is at least 1, for a policy on the menus in a model of the Round domain.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the sizes and types of the model (implicit)
* `M`: the model (implicit)
* `hM`: `M.WF`
* `πr`: the robot's policy (implicit)
* `hπ`: `πr` is a policy on the robot's menus
* `h`: the human
* `s`: the state

The result is `1 ≤ squareCount.val M πr h s`. -/
theorem one_le_squareCount {M : RoundModel n St Ar Ah Γ ℝ} (hM : M.WF)
    {πr : St → FinDist ℝ Ar} (hπ : IsPolicy M.robotMenu πr) (h : Fin n) (s : St) :
    1 ≤ squareCount.val M πr h s := by
  suffices ∀ k s, M.rank s ≤ k → 1 ≤ squareCount.val M πr h s from this _ s le_rfl
  intro k
  induction k with
  | zero =>
    intro s hs
    rw [squareCount_val hM.form, childPairs,
      RoundModel.children_eq_empty_of_rank hM.form (Nat.le_zero.1 hs)]
    simp
  | succ k ih =>
    intro s hs
    rw [squareCount_val hM.form, childPairs, Multiset.map_map]
    refine le_add_of_nonneg_right (Multiset.sum_nonneg fun y hy => ?_)
    obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hy
    have hcc := RoundModel.mem_children.1 hc
    have := RoundModel.rank_lt_of_isChild hM.form hcc
    have hq := RoundModel.aimProb_nonneg (h := h) hM hπ hcc
    have hv := ih c (by omega)
    dsimp only [Function.comp_apply]
    exact add_nonneg (sq_nonneg _) (mul_nonneg hq (by linarith))

/-- **`squareCount` has a local rule** on every part of the Round domain: the term
`q² + q (x − 1)`.

* `𝒟`: the domain (implicit)
* `h𝒟`: `𝒟` is a part of the Round domain

The result is `CountLocalRule squareCount 𝒟 fun q x => q ^ 2 + q * (x - 1)`. -/
theorem squareCount_localRule {𝒟 : RoundDomain ℝ} (h𝒟 : SubDomain 𝒟 (roundDomain ℝ)) :
    CountLocalRule squareCount 𝒟 fun q x => q ^ 2 + q * (x - 1) := by
  rintro m v ⟨n, St, Ar, Ah, Γ, M, πr, h, s, ⟨hM, hπ⟩, rfl, rfl⟩
  have hW : M.WF := h𝒟 M hM
  refine ⟨fun p hp => ?_, squareCount_val hW.form πr h s⟩
  obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hp
  have hcc := RoundModel.mem_children.1 hc
  exact ⟨RoundModel.aimProb_nonneg hW hπ hcc, one_le_squareCount hW hπ h c⟩

end Square

/-- **(CN5) is independent** (the note's Section 4.5): `squareCount` meets (CN0) to (CN4) on
`singletonTreeDomain` and fails (CN5).

**Status**: proved in Lean (`countSquareIndep`).

The result is the proposition. -/
def CountSquareIndep : Prop :=
  AxiomCN0 squareCount singletonTreeDomain ∧ AxiomCN1 squareCount singletonTreeDomain ∧
    AxiomCN2 squareCount singletonTreeDomain ∧ AxiomCN3 squareCount singletonTreeDomain ∧
    AxiomCN4 squareCount singletonTreeDomain ∧ ¬ AxiomCN5 squareCount singletonTreeDomain

/-- `CountSquareIndep` holds: (CN0) to (CN4) from the local rule (`squareCount_localRule`); (CN5)
fails on the two-level trees with the aim probabilities `(1, ½)` of the children, `½` below the
first and `0` below the second, or `(½, 1)`, `1` and `0`: the goals are the same, the counts are
`11/4` and `13/4`.

The result is `CountSquareIndep`. -/
theorem countSquareIndep : CountSquareIndep := by
  have hV := squareCount_localRule singletonTreeDomain_sub
  refine ⟨axiomCN0_of_localRule hV, axiomCN1_of_localRule hV, axiomCN2_of_localRule hV,
    axiomCN3_of_localRule hV fun x => by ring, axiomCN4_of_localRule hV ?_ ?_ ?_, ?_⟩
  · fun_prop
  · intro q q' x hq hlt hx
    nlinarith
  · intro q x x' hq hx hlt
    nlinarith
  · intro h5
    set qA : Bool → ℝ := fun i => if i then 1 else 1 / 2 with hqA_def
    set rA : Bool → Bool → ℝ := fun i _ => if i then 1 / 2 else 0 with hrA_def
    set qB : Bool → ℝ := fun i => if i then 1 / 2 else 1 with hqB_def
    set rB : Bool → Bool → ℝ := fun i _ => if i then 1 else 0 with hrB_def
    have hqA : ∀ i, 0 ≤ qA i ∧ qA i ≤ 1 := by rintro (_ | _) <;> norm_num [qA]
    have hqB : ∀ i, 0 ≤ qB i ∧ qB i ≤ 1 := by rintro (_ | _) <;> norm_num [qB]
    have hrA : ∀ i j, 0 ≤ rA i j ∧ rA i j ≤ 1 := by rintro (_ | _) _ <;> norm_num [rA]
    have hrB : ∀ i j, 0 ≤ rB i j ∧ rB i j ≤ 1 := by rintro (_ | _) _ <;> norm_num [rB]
    have hD : (twoModel Bool Bool qA rA).depthProbs unitPolicy 0 none =
        (twoModel Bool Bool qB rB).depthProbs unitPolicy 0 none := by
      rw [twoModel_depthProbs_root hqA hrA, twoModel_depthProbs_root hqB hrB]
      congr 1
      simp only [univ_bind_eq_sum, univ_map_eq_sum, Fintype.sum_bool, qA, rA, qB, rB, ite_true,
        Bool.false_eq_true, ite_false, mul_one, one_mul, mul_zero, ← Multiset.singleton_add]
      abel
    have e5 := h5 _ _ _ ⟨_, _, _, _, _, _, unitPolicy, 0, none, twoModel_adm hqA hrA, rfl, rfl⟩
      ⟨_, _, _, _, _, _, unitPolicy, 0, none, twoModel_adm hqB hrB, by rw [hD], rfl⟩
    rw [twoModel_val_localRule hV hqA hrA, twoModel_val_localRule hV hqB hrB] at e5
    simp only [Fintype.sum_bool, qA, rA, qB, rB, ite_true, Bool.false_eq_true, ite_false] at e5
    norm_num at e5

/-! ### (CN1) is not implied by (CN0) and (CN5) -/

/-- the count `1 + ∑_g a^(k_g) (p_g + p_g²)/2` over the goals of positive depth (the goal at
depth 0 contributes 1).

* `a`: the discount

The result is the count object. -/
noncomputable def mixCount (a : ℝ) : RoundCountObject ℝ where
  val M πr h s := ((M.depthProbs πr h s).map fun kp => a ^ kp.1 * ((kp.2 + kp.2 ^ 2) / 2)).sum

/-- `mixCount a` meets (CN0): at a state without successors the goals are `(0, 1)` alone.

* `a`: the discount

The result is `AxiomCN0 (mixCount a) 𝒟₀`. -/
theorem mixCount_cn0 (a : ℝ) : AxiomCN0 (mixCount a) 𝒟₀ := by
  intro n St Ar Ah Γ M πr h s hA hs
  have hc : M.children s = ∅ := Finset.eq_empty_of_forall_notMem fun c hc =>
    hs c (RoundModel.mem_children.1 hc)
  show ((M.depthProbs πr h s).map fun kp => a ^ kp.1 * ((kp.2 + kp.2 ^ 2) / 2)).sum = 1
  rw [RoundModel.depthProbs_eq hA.1.1.form, hc]
  norm_num

/-- `mixCount a` meets (CN5): the goals of probability 0 add nothing.

* `a`: the discount

The result is `AxiomCN5 (mixCount a) 𝒟₀`. -/
theorem mixCount_cn5 (a : ℝ) : AxiomCN5 (mixCount a) 𝒟₀ := by
  have key : ∀ m : Multiset (ℕ × ℝ),
      ((m.filter fun kp => kp.2 ≠ 0).map fun kp => a ^ kp.1 * ((kp.2 + kp.2 ^ 2) / 2)).sum =
        (m.map fun kp => a ^ kp.1 * ((kp.2 + kp.2 ^ 2) / 2)).sum := by
    intro m
    induction m using Multiset.induction_on with
    | empty => simp
    | cons kp m ih =>
      by_cases hk : kp.2 = 0
      · rw [Multiset.filter_cons_of_neg (p := fun kp : ℕ × ℝ => kp.2 ≠ 0) m (not_not.2 hk), ih,
          Multiset.map_cons, Multiset.sum_cons, hk]
        simp
      · rw [Multiset.filter_cons_of_pos (p := fun kp : ℕ × ℝ => kp.2 ≠ 0) m hk, Multiset.map_cons,
          Multiset.sum_cons, ih, Multiset.map_cons, Multiset.sum_cons]
  rintro m v v' ⟨n, St, Ar, Ah, Γ, M, πr, h, s, -, hm, rfl⟩
    ⟨n', St', Ar', Ah', Γ', M', πr', h', s', -, hm', rfl⟩
  show ((M.depthProbs πr h s).map fun kp => a ^ kp.1 * ((kp.2 + kp.2 ^ 2) / 2)).sum =
    ((M'.depthProbs πr' h' s').map fun kp => a ^ kp.1 * ((kp.2 + kp.2 ^ 2) / 2)).sum
  rw [← key (M.depthProbs πr h s), hm, ← key (M'.depthProbs πr' h' s'), hm']

/-- `mixCount a` fails (CN1) for `a > 0`: at the root of the two-level trees with the aim
probabilities `(½, ½)` of the children, `(1, 0)` or `(4/5, 2/5)` below the first and `(0, 0)`
below the second, the pairs agree (`V = 1 + a` at the first child, 1 at the second), the counts
differ by `a² (2/5 − 3/8)`.

* `a`: the discount (implicit)
* `ha`: `0 < a`

The result is `¬ AxiomCN1 (mixCount a) 𝒟₀`. -/
theorem mixCount_not_cn1 {a : ℝ} (ha : 0 < a) : ¬ AxiomCN1 (mixCount a) 𝒟₀ := by
  intro h1
  set q : Bool → ℝ := fun _ => 1 / 2 with hq_def
  set rA : Bool → Bool → ℝ := fun i j => if i then (if j then 1 else 0) else 0 with hrA_def
  set rB : Bool → Bool → ℝ := fun i j => if i then (if j then 4 / 5 else 2 / 5) else 0
    with hrB_def
  have hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1 := fun _ => by norm_num [q]
  have hrA : ∀ i j, 0 ≤ rA i j ∧ rA i j ≤ 1 := by rintro (_ | _) (_ | _) <;> norm_num [rA]
  have hrB : ∀ i j, 0 ≤ rB i j ∧ rB i j ≤ 1 := by rintro (_ | _) (_ | _) <;> norm_num [rB]
  have hval : ∀ (r : Bool → Bool → ℝ) (x : Option (Bool × Option Bool)),
      (mixCount a).val (twoModel Bool Bool q r) unitPolicy 0 x =
        (((twoModel Bool Bool q r).depthProbs unitPolicy 0 x).map
          fun kp => a ^ kp.1 * ((kp.2 + kp.2 ^ 2) / 2)).sum := fun _ _ => rfl
  have cA : ∀ i, (mixCount a).val (twoModel Bool Bool q rA) unitPolicy 0 (some (i, none)) =
      if i then 1 + a else 1 := by
    intro i
    rw [hval, twoModel_depthProbs_child hq hrA]
    rcases i with _ | _ <;>
      simp only [univ_map_eq_sum, Fintype.sum_bool, rA, ite_true, Bool.false_eq_true,
        ite_false, Multiset.map_cons, Multiset.map_add, Multiset.map_singleton,
        Multiset.sum_cons, Multiset.sum_add, Multiset.sum_singleton] <;> ring
  have cB : ∀ i, (mixCount a).val (twoModel Bool Bool q rB) unitPolicy 0 (some (i, none)) =
      if i then 1 + a else 1 := by
    intro i
    rw [hval, twoModel_depthProbs_child hq hrB]
    rcases i with _ | _ <;>
      simp only [univ_map_eq_sum, Fintype.sum_bool, rB, ite_true, Bool.false_eq_true,
        ite_false, Multiset.map_cons, Multiset.map_add, Multiset.map_singleton,
        Multiset.sum_cons, Multiset.sum_add, Multiset.sum_singleton] <;> ring
  have hpairs : childPairs (mixCount a) (twoModel Bool Bool q rB) unitPolicy 0 none =
      childPairs (mixCount a) (twoModel Bool Bool q rA) unitPolicy 0 none := by
    rw [twoModel_childPairs_root, twoModel_childPairs_root]
    exact Multiset.map_congr rfl fun i _ => by rw [cA, cB]
  have e1 := h1 _ _ _ ⟨_, _, _, _, _, _, unitPolicy, 0, none, twoModel_adm hq hrA, rfl, rfl⟩
    ⟨_, _, _, _, _, _, unitPolicy, 0, none, twoModel_adm hq hrB, hpairs, rfl⟩
  rw [hval, hval, twoModel_depthProbs_root hq hrA, twoModel_depthProbs_root hq hrB] at e1
  simp only [univ_bind_eq_sum, univ_map_eq_sum, Fintype.sum_bool, q, rA, rB, ite_true,
    Bool.false_eq_true, ite_false, Multiset.map_cons, Multiset.map_add, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_add, Multiset.sum_singleton] at e1
  nlinarith [mul_pos ha ha]

/-- **(CN1) is not implied by (CN0) and (CN5)** (the note's Section 4.5, in the readings on
realised multisets): `mixCount a` meets (CN0) and (CN5) on `singletonTreeDomain` and fails
(CN1). The note's claim that it also meets (CN2), (CN3) and continuity needs readings on the
children of one model: in the readings of the library (CN0) and (CN2) give (CN1)
(`axiomCN1_of_CN2`).

**Status**: proved in Lean (`countMixIndep`).

The result is the proposition. -/
def CountMixIndep : Prop :=
  ∀ a : ℝ, 0 < a →
    AxiomCN0 (mixCount a) singletonTreeDomain ∧ AxiomCN5 (mixCount a) singletonTreeDomain ∧
      ¬ AxiomCN1 (mixCount a) singletonTreeDomain

/-- `CountMixIndep` holds (`mixCount_cn0`, `mixCount_cn5`, `mixCount_not_cn1`).

The result is `CountMixIndep`. -/
theorem countMixIndep : CountMixIndep :=
  fun _ ha => ⟨mixCount_cn0 _, mixCount_cn5 _, mixCount_not_cn1 ha⟩

/-- **The note's claim on `mixCount`** (Section 4.5), in the readings on realised multisets:
`mixCount a` meets (CN0), (CN2), (CN3), the continuity of (CN4) and (CN5), and fails (CN1).

**Status**: false in Lean (`not_countMixIndepNote`): (CN0) and (CN2) give (CN1)
(`axiomCN1_of_CN2`). What holds is `CountMixIndep`.

The result is the proposition. -/
def CountMixIndepNote : Prop :=
  ∀ a : ℝ, 0 < a →
    AxiomCN0 (mixCount a) singletonTreeDomain ∧ AxiomCN2 (mixCount a) singletonTreeDomain ∧
      AxiomCN3 (mixCount a) singletonTreeDomain ∧
      AxiomCN4Cont (mixCount a) singletonTreeDomain ∧
      AxiomCN5 (mixCount a) singletonTreeDomain ∧ ¬ AxiomCN1 (mixCount a) singletonTreeDomain

/-- `CountMixIndepNote` fails: at `a = 1`, (CN0) and (CN2) would give (CN1) (`axiomCN1_of_CN2`,
with a leaf of a two-level tree model for the empty multiset).

The result is `¬ CountMixIndepNote`. -/
theorem not_countMixIndepNote : ¬ CountMixIndepNote := by
  intro hN
  obtain ⟨h0, h2, -, -, -, hn1⟩ := hN 1 one_pos
  have hq : ∀ _ : Bool, (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1 := fun _ => ⟨le_rfl, zero_le_one⟩
  have hr : ∀ (_ _ : Bool), (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1 := fun _ _ => ⟨le_rfl, zero_le_one⟩
  exact hn1 (axiomCN1_of_CN2 h0 h2 ⟨_, _, _, _, _, _,
    twoModel Bool Bool (fun _ => 0) (fun _ _ => 0), unitPolicy, 0, some (true, some true),
    twoModel_adm hq hr, twoModel_childPairs_leaf _ _ _ _ _, rfl⟩)


/-! ### The product of two chains -/

namespace RoundModel

variable {n : ℕ} {St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ : Type}

/-- a successor in a product is a pair of successors.

* `n`: the number of humans (implicit)
* `St₁`, `Ar₁`, `Ah₁`, `Γ₁`, `St₂`, `Ar₂`, `Ah₂`, `Γ₂`: the states, actions and goal labels of
  the two models (implicit)
* `M₁`, `M₂`: the two models (implicit)
* `s`, `c`: the pairs of states (implicit)
* `hc`: `(M₁.prod M₂).IsChild s c`

The result is `M₁.IsChild s.1 c.1 ∧ M₂.IsChild s.2 c.2`. -/
theorem prod_isChild {M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ ℝ} {M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ ℝ}
    {s c : St₁ × St₂} (hc : (M₁.prod M₂).IsChild s c) :
    M₁.IsChild s.1 c.1 ∧ M₂.IsChild s.2 c.2 := by
  obtain ⟨hs, ar, har, as, has, hch⟩ := hc
  obtain ⟨hs₁, hs₂⟩ := Bool.or_eq_false_iff.1 hs
  obtain ⟨har₁, har₂⟩ := List.mem_product.1 har
  obtain ⟨has₁, has₂⟩ := RoundModel.prod_jointAction M₁ M₂ has
  have hch' : ((M₁.trans s.1 ar.1 (as.map Prod.fst)).prod
      (M₂.trans s.2 ar.2 (as.map Prod.snd))).Charges c := hch
  obtain ⟨c₁, c₂⟩ := FinDist.Charges.of_prod hch'
  exact ⟨⟨hs₁, ar.1, har₁, _, has₁, c₁⟩, ⟨hs₂, ar.2, har₂, _, has₂, c₂⟩⟩

/-- **the goals of a product of models with singleton goals are the singletons** of the pairs.

* `n`: the number of humans (implicit)
* `St₁`, `Ar₁`, `Ah₁`, `Γ₁`, `St₂`, `Ar₂`, `Ah₂`, `Γ₂`: the states, actions and goal labels of
  the two models (implicit)
* `M₁`, `M₂`: the two models (implicit)
* `h₁`: `M₁.SingletonGoals`
* `h₂`: `M₂.SingletonGoals`

The result is `(M₁.prod M₂).SingletonGoals`. -/
theorem prod_singletonGoals {M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ ℝ}
    {M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ ℝ} (h₁ : M₁.SingletonGoals) (h₂ : M₂.SingletonGoals) :
    (M₁.prod M₂).SingletonGoals := by
  have hpair : ∀ {g₁ : Γ₁} {g₂ : Γ₂} {t₁ : St₁} {t₂ : St₂}, M₁.IsSingletonOf g₁ t₁ →
      M₂.IsSingletonOf g₂ t₂ → (M₁.prod M₂).IsSingletonOf (g₁, g₂) (t₁, t₂) := by
    intro g₁ g₂ t₁ t₂ e₁ e₂ x
    change (M₁.target g₁ x.1 && M₂.target g₂ x.2) = true ↔ x = (t₁, t₂)
    rw [Bool.and_eq_true, e₁, e₂, Prod.ext_iff]
  intro h
  refine ⟨fun g hg => ?_, fun t => ?_⟩
  · obtain ⟨hg₁, hg₂⟩ := List.mem_product.1 hg
    obtain ⟨t₁, e₁⟩ := (h₁ h).1 g.1 hg₁
    obtain ⟨t₂, e₂⟩ := (h₂ h).1 g.2 hg₂
    exact ⟨(t₁, t₂), hpair e₁ e₂⟩
  · obtain ⟨g₁, ⟨hg₁, e₁⟩, u₁⟩ := (h₁ h).2 t.1
    obtain ⟨g₂, ⟨hg₂, e₂⟩, u₂⟩ := (h₂ h).2 t.2
    refine ⟨(g₁, g₂), ⟨List.mem_product.2 ⟨hg₁, hg₂⟩, hpair e₁ e₂⟩, ?_⟩
    rintro ⟨g₁', g₂'⟩ ⟨hg', e'⟩
    obtain ⟨hg₁', hg₂'⟩ := List.mem_product.1 hg'
    have ht : (M₁.target g₁' t.1 && M₂.target g₂' t.2) = true := (e' t).2 rfl
    rw [Bool.and_eq_true] at ht
    have e₁' : M₁.IsSingletonOf g₁' t.1 := fun x => by
      have := e' (x, t.2)
      change (M₁.target g₁' x && M₂.target g₂' t.2) = true ↔ (x, t.2) = t at this
      rw [ht.2, Bool.and_true, Prod.ext_iff] at this
      simpa using this
    have e₂' : M₂.IsSingletonOf g₂' t.2 := fun x => by
      have := e' (t.1, x)
      change (M₁.target g₁' t.1 && M₂.target g₂' x) = true ↔ (t.1, x) = t at this
      rw [ht.1, Bool.true_and, Prod.ext_iff] at this
      simpa using this
    rw [u₁ g₁' ⟨hg₁', e₁'⟩, u₂ g₂' ⟨hg₂', e₂'⟩]

variable {St Ar Ah Γ : Type}

/-- **Assumption T where every state has at most one successor**, in a model of the Round domain
with singleton goals: both sides are 1.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the sizes and types of the model (implicit)
* `M`: the model (implicit)
* `hM`: `M.WF`
* `hS`: `M.SingletonGoals`
* `honly`: two successors of a state are equal
* `πr`: the robot's policy (implicit)
* `hπ`: `πr` is a policy on the robot's menus
* `h`: the human

The result is `M.AssumptionT πr h`. -/
theorem assumptionT_of_only {M : RoundModel n St Ar Ah Γ ℝ} (hM : M.WF) (hS : M.SingletonGoals)
    (honly : ∀ s c c', M.IsChild s c → M.IsChild s c' → c' = c) {πr : St → FinDist ℝ Ar}
    (hπ : IsPolicy M.robotMenu πr) (h : Fin n) : M.AssumptionT πr h := by
  intro g hg t _ s c hc _
  rw [aimProb_only hM hS hπ hc fun c' hc' => honly s c c' hc hc']
  exact stepLaw_toFinsupp_only hM hπ (hM.cond_joint h g hg) hc.1 fun c' hc' => honly s c c' hc hc'

end RoundModel

/-- the chain `0 → 1` on `Fin 2`.

The result is a `FinTree (Fin 2)`. -/
def stepTree : FinTree (Fin 2) where
  all := [0, 1]
  all_nodup := by decide
  mem_all := by decide
  par v := if v = 0 then none else some 0
  rank v := if v = 0 then 1 else 0
  rank_lt := by decide

/-- the successors in the model of the chain `0 → 1`: `1` is the successor of `0`, and there is
no other.

* `q`: the aim probabilities
* `x`, `c`: the states

The result is `(stepTree.treeModel q).IsChild x c ↔ x = 0 ∧ c = 1`. -/
theorem stepTree_isChild (q : Fin 2 → ℝ) (x c : Fin 2) :
    (stepTree.treeModel q).IsChild x c ↔ x = 0 ∧ c = 1 := by
  rw [FinTree.treeModel_isChild]
  revert x c
  decide

/-- **the product of two chains `0 → 1` with the aim probability 1**.

The result is a model of the Round domain on `Fin 2 × Fin 2`. -/
noncomputable def stepProd : RoundModel 1 (Fin 2 × Fin 2) (Unit × Unit)
    (TreeAct (Fin 2) × TreeAct (Fin 2)) (Fin 2 × Fin 2) ℝ :=
  (stepTree.treeModel fun _ => 1).prod (stepTree.treeModel fun _ => 1)

/-- the successors in `stepProd`: `(1, 1)` is the only successor, of `(0, 0)` only.

* `s`, `c`: the pairs of states (implicit)
* `hc`: `stepProd.IsChild s c`

The result is `s = (0, 0) ∧ c = (1, 1)`. -/
theorem stepProd_isChild {s c : Fin 2 × Fin 2} (hc : stepProd.IsChild s c) :
    s = (0, 0) ∧ c = (1, 1) := by
  obtain ⟨h₁, h₂⟩ := RoundModel.prod_isChild hc
  obtain ⟨e₁, f₁⟩ := (stepTree_isChild _ _ _).1 h₁
  obtain ⟨e₂, f₂⟩ := (stepTree_isChild _ _ _).1 h₂
  exact ⟨Prod.ext e₁ e₂, Prod.ext f₁ f₂⟩

/-- `stepProd` is a model of the Round domain.

It has no parameters; the result is `stepProd.WF`. -/
theorem stepProd_wf : stepProd.WF :=
  RoundModel.prod_wf _ _ (FinTree.treeModel_wf fun _ => ⟨zero_le_one, le_rfl⟩)
    (FinTree.treeModel_wf fun _ => ⟨zero_le_one, le_rfl⟩)

/-- `stepProd` has singleton goals.

It has no parameters; the result is `stepProd.SingletonGoals`. -/
theorem stepProd_singletonGoals : stepProd.SingletonGoals :=
  RoundModel.prod_singletonGoals
    (FinTree.treeModel_singletonTree fun _ => ⟨zero_le_one, le_rfl⟩).2.1
    (FinTree.treeModel_singletonTree fun _ => ⟨zero_le_one, le_rfl⟩).2.1

/-- **`stepProd` lies in 𝒟₀**: at most one successor per state.

It has no parameters; the result is `stepProd.SingletonTree`. -/
theorem stepProd_singletonTree : stepProd.SingletonTree := by
  have honly : ∀ s c c', stepProd.IsChild s c → stepProd.IsChild s c' → c' = c :=
    fun _ _ _ hc hc' => (stepProd_isChild hc').2.trans (stepProd_isChild hc).2.symm
  refine ⟨stepProd_wf, stepProd_singletonGoals, fun s s' c hs hs' => ?_, fun πr hπ h =>
    RoundModel.assumptionT_of_only stepProd_wf stepProd_singletonGoals honly hπ h⟩
  exact (stepProd_isChild hs).1.trans (stepProd_isChild hs').1.symm

/-- N2 at a state without successors is 1.

* `a`: the discount factor
* `ζ`: the exponent
* `n`, `St`, `Ar`, `Ah`, `Γ`: the sizes and types of the model (implicit)
* `M`: the model (implicit)
* `hM`: the laws of the form of `M`
* `πr`: the robot's policy
* `h`: the human
* `s`: the state (implicit)
* `hs`: `s` has no successor

The result is `(n2Count a ζ).val M πr h s = 1`. -/
theorem n2Count_val_leaf (a ζ : ℝ) {n : ℕ} {St Ar Ah Γ : Type} {M : RoundModel n St Ar Ah Γ ℝ}
    (hM : M.toRoundForm.WF) (πr : St → FinDist ℝ Ar) (h : Fin n) {s : St}
    (hs : ∀ c, ¬ M.IsChild s c) : (n2Count a ζ).val M πr h s = 1 := by
  have hc : M.children s = ∅ := Finset.eq_empty_of_forall_notMem fun c hc =>
    hs c (RoundModel.mem_children.1 hc)
  rw [n2Count_val a ζ hM, childPairs, hc]
  simp [n2Rule]

/-- **N2 at a state with one successor** of count 1 and aim probability 1 is `1 + a^ζ`.

* `a`: the discount factor
* `ζ`: the exponent
* `n`, `St`, `Ar`, `Ah`, `Γ`: the sizes and types of the model (implicit)
* `M`: the model (implicit)
* `hM`: the laws of the form of `M`
* `πr`: the robot's policy
* `h`: the human
* `s`, `c`: the state and its successor (implicit)
* `hch`: the successors of `s` are `{c}`
* `hq`: `M.aimProb πr h s c = 1`
* `hc`: `c` has no successor

The result is `(n2Count a ζ).val M πr h s = 1 + a ^ ζ`. -/
theorem n2Count_val_chain (a ζ : ℝ) {n : ℕ} {St Ar Ah Γ : Type} {M : RoundModel n St Ar Ah Γ ℝ}
    (hM : M.toRoundForm.WF) (πr : St → FinDist ℝ Ar) (h : Fin n) {s c : St}
    (hch : (M.children s).val = c ::ₘ 0) (hq : M.aimProb πr h s c = 1)
    (hc : ∀ c', ¬ M.IsChild c c') : (n2Count a ζ).val M πr h s = 1 + a ^ ζ := by
  rw [n2Count_val a ζ hM, childPairs, hch, Multiset.map_cons, Multiset.map_zero, hq,
    n2Count_val_leaf a ζ hM πr h hc]
  simp [n2Rule]

/-- **the product falls short** (the note's Section 4.6): the synchronous product of two chains
`0 → 1` with the aim probability 1 lies in `singletonTreeDomain`, and N2 is `1 + a^ζ` there and
at each factor, so `I = λ ld V` of the product is `λ ld (1 + a^ζ)` short of the sum.

**Status**: proved in Lean (`countProdShort`).

The result is the proposition. -/
def CountProdShort : Prop :=
  ∀ a ζ : ℝ, 0 < a → 0 < ζ →
    ((stepTree.treeModel fun _ => 1).prod (stepTree.treeModel fun _ => 1)).SingletonTree ∧
    (n2Count a ζ).val ((stepTree.treeModel fun _ => 1).prod (stepTree.treeModel fun _ => 1))
        (RoundModel.prodPolicy unitPolicy unitPolicy) 0 (0, 0) = 1 + a ^ ζ ∧
    (n2Count a ζ).val (stepTree.treeModel fun _ => 1) unitPolicy 0 0 = 1 + a ^ ζ

/-- `CountProdShort` holds: in the product and in each factor the state 0 has one successor,
with the aim probability 1 (`RoundModel.aimProb_only`) and without successors.

The result is `CountProdShort`. -/
theorem countProdShort : CountProdShort := by
  intro a ζ _ _
  have hq1 : ∀ _ : Fin 2, (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 := fun _ => ⟨zero_le_one, le_rfl⟩
  have hπ1 : IsPolicy (stepTree.treeModel fun _ => (1 : ℝ)).robotMenu (unitPolicy (K := ℝ)) :=
    unitPolicy_isPolicy _ fun _ => rfl
  have hπ : IsPolicy stepProd.robotMenu
      (RoundModel.prodPolicy (unitPolicy (K := ℝ)) (unitPolicy (K := ℝ))) :=
    RoundModel.prodPolicy_isPolicy hπ1 hπ1
  refine ⟨stepProd_singletonTree, ?_, ?_⟩
  · have h11 : stepProd.IsChild (0, 0) (1, 1) := by
      obtain ⟨c, hc⟩ := RoundModel.exists_isChild stepProd_wf hπ (s := (0, 0)) rfl
      rwa [(stepProd_isChild hc).2] at hc
    have hch : (stepProd.children (0, 0)).val = (1, 1) ::ₘ 0 := by
      have : stepProd.children (0, 0) = {(1, 1)} := by
        ext c
        rw [RoundModel.mem_children, Finset.mem_singleton]
        exact ⟨fun hc => (stepProd_isChild hc).2, fun hc => hc ▸ h11⟩
      rw [this, Finset.singleton_val, Multiset.cons_zero]
    exact n2Count_val_chain a ζ stepProd_wf.form _ 0 hch
      (RoundModel.aimProb_only stepProd_wf stepProd_singletonGoals hπ h11
        fun c' hc' => (stepProd_isChild hc').2)
      fun c' hc' => by simpa using (stepProd_isChild hc').1
  · have hW := FinTree.treeModel_wf (T := stepTree) hq1
    have hch : ((stepTree.treeModel fun _ => (1 : ℝ)).children 0).val = 1 ::ₘ 0 := by
      rw [FinTree.treeModel_children_val]
      rfl
    have h01 : (stepTree.treeModel fun _ => (1 : ℝ)).IsChild 0 1 :=
      (stepTree_isChild _ _ _).2 ⟨rfl, rfl⟩
    exact n2Count_val_chain a ζ hW.form _ 0 hch
      (RoundModel.aimProb_only hW (FinTree.treeModel_singletonTree hq1).2.1 hπ1 h01
        fun c' hc' => ((stepTree_isChild _ _ _).1 hc').2)
      fun c' hc' => by simpa using ((stepTree_isChild _ _ _).1 hc').1


/-! ### (CN2) on the children of one model -/

namespace FinTree

variable {St : Type} [DecidableEq St]

/-- **the tree with some children of `x` cut off**: every child `v` of `x` with `P v` becomes a
root (with its subtree); the rest is as in `T`.

* `St`: the states (implicit)
* `[DecidableEq St]`: states are compared
* `T`: the tree
* `x`: the state whose children are cut
* `P`: the children to cut

The result is a `FinTree St`. -/
def cutAt (T : FinTree St) (x : St) (P : St → Bool) : FinTree St where
  all := T.all
  all_nodup := T.all_nodup
  mem_all := T.mem_all
  par v := if T.par v = some x ∧ P v = true then none else T.par v
  rank := T.rank
  rank_lt u v h := by
    split_ifs at h with hc
    exact T.rank_lt u v h

/-- the cut leaves the children of every state other than `x` as they are.

* `St`: the states (implicit)
* `[DecidableEq St]`: states are compared
* `T`: the tree
* `x`, `w`: the state whose children are cut and another state (implicit)
* `P`: the children to cut
* `hw`: `w ≠ x`

The result is `(T.cutAt x P).kids w = T.kids w`. -/
theorem kids_cutAt_of_ne (T : FinTree St) {x w : St} (P : St → Bool) (hw : w ≠ x) :
    (T.cutAt x P).kids w = T.kids w := by
  unfold kids
  apply List.filter_congr
  intro v _
  simp only [cutAt]
  split_ifs with hc
  · simp [hc.1, Ne.symm hw]
  · rfl

/-- the children of `x` after the cut are those not cut.

* `St`: the states (implicit)
* `[DecidableEq St]`: states are compared
* `T`: the tree
* `x`: the state whose children are cut
* `P`: the children to cut

The result is `(T.cutAt x P).kids x = (T.kids x).filter fun v => !P v`. -/
theorem kids_cutAt_self (T : FinTree St) (x : St) (P : St → Bool) :
    (T.cutAt x P).kids x = (T.kids x).filter fun v => !P v := by
  unfold kids
  rw [List.filter_filter]
  apply List.filter_congr
  intro v _
  simp only [cutAt]
  by_cases h1 : T.par v = some x <;> by_cases h2 : P v = true <;> simp [h1, h2]

/-- the cut leaves the spill of every state other than `x` as it is.

* `St`: the states (implicit)
* `[DecidableEq St]`: states are compared
* `T`: the tree
* `x`, `w`: the state whose children are cut and another state (implicit)
* `P`: the children to cut
* `hw`: `w ≠ x`
* `c`: the child aimed at

The result is `(T.cutAt x P).spill w c = T.spill w c`. -/
theorem spill_cutAt_of_ne (T : FinTree St) {x w : St} (P : St → Bool) (hw : w ≠ x) (c : St) :
    (T.cutAt x P).spill w c = T.spill w c := by
  unfold spill
  rw [T.kids_cutAt_of_ne P hw]

end FinTree

/-- a list without repetitions of at least two entries has an entry other than any given `c`.

* `[DecidableEq St]`: equality in `St` can be decided
* `St`: the entries (implicit)
* `l`: the list (implicit)
* `hl`: `l` has no repetitions
* `h2`: `2 ≤ l.length`
* `c`: the given entry

The result is `∃ v ∈ l, v ≠ c`. -/
theorem exists_ne_of_nodup_of_two_le {St : Type} [DecidableEq St] {l : List St} (hl : l.Nodup)
    (h2 : 2 ≤ l.length) (c : St) : ∃ v ∈ l, v ≠ c := by
  have h1 : 1 < l.toFinset.card := by rw [List.toFinset_card_of_nodup hl]; omega
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.1 h1
  by_cases huc : u = c
  · exact ⟨v, List.mem_toFinset.1 hv, fun h => huv (huc.trans h.symm)⟩
  · exact ⟨u, List.mem_toFinset.1 hu, huc⟩

open FinTree in
/-- **The cut leaves the goals below `x` as they are**: at every state of rank below that of
`x` the depths and probabilities of the goals are those of the tree before the cut.

* `St`: the states (implicit)
* `[DecidableEq St]`: states are compared
* `T`: the tree
* `q`: the aim probabilities
* `hq`: `0 ≤ q v ≤ 1` for every `v`
* `x`: the state whose children are cut
* `P`: the children to cut
* `k`: a bound on the rank (for the induction)
* `w`: the state

The result is the equation of the two multisets `depthProbs` at `w`, for the rank of `w` below
`k` and below that of `x`. -/
theorem depthProbs_cutAt {St : Type} [DecidableEq St] (T : FinTree St) (q : St → ℝ)
    (hq : ∀ v, 0 ≤ q v ∧ q v ≤ 1) (x : St) (P : St → Bool) :
    ∀ k w, T.rank w < k → T.rank w < T.rank x →
      ((T.cutAt x P).treeModel q).depthProbs unitPolicy 0 w =
        (T.treeModel q).depthProbs unitPolicy 0 w := by
  have hπ : IsPolicy (T.treeModel q).robotMenu (unitPolicy (K := ℝ)) :=
    unitPolicy_isPolicy _ fun _ => rfl
  have hπ' : IsPolicy ((T.cutAt x P).treeModel q).robotMenu (unitPolicy (K := ℝ)) :=
    unitPolicy_isPolicy _ fun _ => rfl
  intro k
  induction k with
  | zero => intro w hw; omega
  | succ k ih =>
    intro w hw hwx
    have hne : w ≠ x := fun h => by subst h; omega
    rw [RoundModel.depthProbs_eq (treeModel_wf hq).form,
      RoundModel.depthProbs_eq (treeModel_wf hq).form, treeModel_children_val,
      treeModel_children_val, T.kids_cutAt_of_ne P hne]
    congr 1
    apply Multiset.bind_congr
    intro c hc
    have hc₁ : T.par c = some w := mem_kids.1 (Multiset.mem_coe.1 hc)
    have hc₂ : (T.cutAt x P).par c = some w := by
      rw [← mem_kids, T.kids_cutAt_of_ne P hne]
      exact Multiset.mem_coe.1 hc
    have hr : T.rank c < T.rank w := T.rank_lt w c hc₁
    rw [ih c (by omega) (by omega), treeModel_aimProb hπ' 0 hc₂, treeModel_aimProb hπ 0 hc₁,
      T.spill_cutAt_of_ne P hne]

/-- **Axiom (CN2) on the children of one model** (a reading beside `AxiomCN2`): in a tree model
of 𝒟₀, if the children of `x` are split into two parts of at least two children each, `V(x) − 1`
is the sum of `V(x) − 1` in the two trees in which one part is cut off. With at least two
children in each part, the aim probabilities of the children stay (`q v`).

* `V`: the count

The result is that proposition. -/
def AxiomCN2Cut (V : RoundCountObject ℝ) : Prop :=
  ∀ {St : Type} [DecidableEq St] (T : FinTree St) (q : St → ℝ), (∀ v, 0 ≤ q v ∧ q v ≤ 1) →
    ∀ (x : St) (P : St → Bool), 2 ≤ ((T.kids x).filter P).length →
      2 ≤ ((T.kids x).filter fun v => !P v).length →
      V.val (T.treeModel q) unitPolicy 0 x - 1 =
        (V.val ((T.cutAt x fun v => !P v).treeModel q) unitPolicy 0 x - 1) +
          (V.val ((T.cutAt x P).treeModel q) unitPolicy 0 x - 1)

open FinTree in
/-- **`mixCount a` meets (CN2) on the children of one model**: with at least two children in
each part, the aim probabilities of the children of `x` are `q c` before and after the cut, the
goals below them stay (`depthProbs_cutAt`), and the goals of positive depth split over the two
parts.

* `a`: the discount

The result is `AxiomCN2Cut (mixCount a)`. -/
theorem mixCount_cn2Cut (a : ℝ) : AxiomCN2Cut (mixCount a) := by
  intro St _ T q hq x P hP hnP
  set H : St → Multiset (ℕ × ℝ) := fun c =>
    ((T.treeModel q).depthProbs unitPolicy 0 c).map fun kp => (kp.1 + 1, q c * kp.2) with hH
  have key : ∀ T' : FinTree St, (∀ c ∈ T'.kids x, (T'.treeModel q).depthProbs unitPolicy 0 c =
      (T.treeModel q).depthProbs unitPolicy 0 c) → 2 ≤ (T'.kids x).length →
      (T'.treeModel q).depthProbs unitPolicy 0 x =
        (0, 1) ::ₘ (↑(T'.kids x) : Multiset St).bind H := by
    intro T' hdp h2
    have hπ' : IsPolicy (T'.treeModel q).robotMenu (unitPolicy (K := ℝ)) :=
      unitPolicy_isPolicy _ fun _ => rfl
    rw [RoundModel.depthProbs_eq (treeModel_wf hq).form, treeModel_children_val]
    congr 1
    apply Multiset.bind_congr
    intro c hc
    have hc' := Multiset.mem_coe.1 hc
    obtain ⟨v, hv, hne⟩ := exists_ne_of_nodup_of_two_le (T'.kids_nodup x) h2 c
    rw [hdp c hc', treeModel_aimProb_of_sibling hπ' 0 (mem_kids.1 hc') ⟨v, mem_kids.1 hv, hne⟩]
  have hcut : ∀ Q : St → Bool, ∀ c ∈ (T.cutAt x Q).kids x,
      ((T.cutAt x Q).treeModel q).depthProbs unitPolicy 0 c =
        (T.treeModel q).depthProbs unitPolicy 0 c := by
    intro Q c hc
    rw [kids_cutAt_self, List.mem_filter] at hc
    exact depthProbs_cutAt T q hq x Q _ c (Nat.lt_succ_self _) (T.rank_lt x c (mem_kids.1 hc.1))
  have hlen := List.length_filter_le P (T.kids x)
  have e₀ := key T (fun _ _ => rfl) (by omega)
  have e₁ := key (T.cutAt x fun v => !P v) (hcut _) (by
    rw [kids_cutAt_self]; simpa only [Bool.not_not] using hP)
  have e₂ := key (T.cutAt x P) (hcut _) (by rw [kids_cutAt_self]; exact hnP)
  rw [kids_cutAt_self] at e₁ e₂
  simp only [Bool.not_not] at e₁
  have hsplit : (↑(T.kids x) : Multiset St) =
      ↑((T.kids x).filter P) + ↑((T.kids x).filter fun v => !P v) := by
    rw [Multiset.coe_add, Multiset.coe_eq_coe]
    exact (List.filter_append_perm P (T.kids x)).symm
  simp only [mixCount]
  rw [e₀, e₁, e₂, hsplit, Multiset.add_bind]
  simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_add, Multiset.sum_add]
  ring

/-- **The example of 4.5 with (CN2) on the children of one model**: `mixCount a` meets (CN0),
(CN2) in the reading `AxiomCN2Cut` and (CN5) on `singletonTreeDomain`, and fails (CN1).

**Status**: proved in Lean (`countMixIndepCut`).

The result is the proposition. -/
def CountMixIndepCut : Prop :=
  ∀ a : ℝ, 0 < a →
    AxiomCN0 (mixCount a) singletonTreeDomain ∧ AxiomCN2Cut (mixCount a) ∧
      AxiomCN5 (mixCount a) singletonTreeDomain ∧ ¬ AxiomCN1 (mixCount a) singletonTreeDomain

/-- `CountMixIndepCut` holds (`mixCount_cn0`, `mixCount_cn2Cut`, `mixCount_cn5`,
`mixCount_not_cn1`): so (CN1) does not follow from (CN0), (CN2) in this reading and (CN5).

The result is `CountMixIndepCut`. -/
theorem countMixIndepCut : CountMixIndepCut :=
  fun _ ha => ⟨mixCount_cn0 _, mixCount_cn2Cut _, mixCount_cn5 _, mixCount_not_cn1 ha⟩

end SafeAgents

import SafeAgents.Power.Axioms.CountGraph
import SafeAgents.Power.Axioms.CountTreeExamples
import SafeAgents.Power.Axioms.Weight

/-!
# Step G2 of the bridge: weights on states

Step J9 of `notes/phase-a-g-semimarkov.md`, Section 6: the step G2 of the note's Section 5.2.

* **The masses** (`RoundModel.mass`): the weight `Ψ(s)` of a state in the model's weight
  (ruling 25); the domain 𝒟₂ (`weightedDagDomain`): the models of 𝒟₁ with the masses in
  `(0, 1]`.
* **N2-w** (`n2WeightCount a ζ p₀`): `V(s) = 1 + Σ_c (Ψ(c)/p₀)^(1−ζ) (a q_c)^ζ V(c)`, the kernel
  `w(c)^(1−ζ) q^ζ` of the note with `w = Ψ/p₀` (`n2WeightCount_eq`); with equal masses `p₀` it
  is N2 (`n2WeightCount_unit`).
* **The axioms of G2.** `AxiomG2Compat` (the compatibility axiom): with equal masses `p₀` the
  count is a count of G1, one that meets (CN0) to (CN6) on 𝒟₁. `AxiomG2Shape`: on 𝒟₂ the count
  is N2 for some `a > 0` and `ζ` with a factor `W(Ψ(c)) ≥ 0` of the mass of each successor
  (`G2ShapeWith`), the form in which the note states (W2). `AxiomG2Split`: splitting a successor
  of mass `p₁ + p₂` into two of masses `p₁`, `p₂` with the same count, reached with
  `q p_i/(p₁ + p₂)`, leaves the count (in the reading on realised triples
  `(Ψ(c), q_c, V(c))`, `CountRecW`).
* `FirstTheoremCountWeighted` (`firstTheoremCountWeighted`): the three axioms give N2-w on 𝒟₂
  for some `a, ζ > 0`. The split is (W2) for two parts (`axiomW2Binary_of_split`, realised in
  tree models with masses, `FinTree.weightedModel`), `firstTheoremCountGraphN2` gives N2 with
  equal masses, and `weightTheorem_binary` gives `W(p) = W(p₀) (p/p₀)^(1−ζ)`. N2-w meets the
  three axioms (`n2WeightCount_compat`, `n2WeightCount_shape`, `n2WeightCount_split`), so the
  theorem is not empty.
* **The root term** (the note's [open] point). In the reading in which each goal `{t}` carries
  the weight of its own mass, `V(s) = W(Ψ(s)) + Σ_c (a q_c)^ζ V(c)` (`RootWeightSplit`), the
  split with a shared future forces `ζ = 1` (`rootWeightSplit_exponent`); a constant weight
  meets it at `ζ = 1` (`rootWeightSplit_const`).

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

namespace RoundModel

variable {n : ℕ} {St Ar Ah Γ : Type}

/-- **the mass of a state**: its weight `Ψ(s)` in the model's weight (ruling 25).

* `n`, `St`, `Ar`, `Ah`, `Γ`: the humans, states, actions and goal labels (implicit)
* `M`: the model
* `s`: the state

The result is a real. -/
noncomputable def mass (M : RoundModel n St Ar Ah Γ ℝ) (s : St) : ℝ := M.weight.toFinsupp s

/-- **the fold of a rule with masses**: `1 + Σ_c G(Ψ(c), q_c, value of c)` over the successors,
with the fuel `k` (1 when the fuel is out).

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `mass` (implicit)
* `M`: the model
* `πr`: the robot's policy
* `h`: the human
* `G`: the term of a successor from its mass, aim probability and value
* `k`: the fuel
* `s`: the state

The result is a real. -/
noncomputable def wFold (M : RoundModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar) (h : Fin n)
    (G : ℝ → ℝ → ℝ → ℝ) : ℕ → St → ℝ
  | 0, _ => 1
  | k + 1, s => 1 + ∑ c ∈ M.children s, G (M.mass c) (M.aimProb πr h s c) (M.wFold πr h G k c)

/-- the fold does not change with more fuel once the fuel exceeds the rank.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `mass` (implicit)
* `M`: the model (implicit)
* `hM`: the laws of the form of `M`
* `πr`: the robot's policy
* `h`: the human
* `G`: the term of a successor
* `k`: the fuel
* `s`: the state
* `j`: the extra fuel

The result is `M.wFold πr h G (k + j) s = M.wFold πr h G k s` for `M.rank s < k`. -/
theorem wFold_add {M : RoundModel n St Ar Ah Γ ℝ} (hM : M.toRoundForm.WF)
    (πr : St → FinDist ℝ Ar) (h : Fin n) (G : ℝ → ℝ → ℝ → ℝ) :
    ∀ k s, M.rank s < k → ∀ j, M.wFold πr h G (k + j) s = M.wFold πr h G k s := by
  intro k
  induction k with
  | zero => intro s hs; omega
  | succ k ih =>
    intro s hs j
    rw [Nat.add_right_comm]
    simp only [wFold]
    refine congrArg (1 + ·) (Finset.sum_congr rfl fun c hc => ?_)
    have := rank_lt_of_isChild hM (mem_children.1 hc)
    rw [ih c (by omega) j]

end RoundModel

/-- **N2-w** (the note's Section 5.2): `V(s) = 1 + Σ_c (Ψ(c)/p₀)^(1−ζ) (a q_c)^ζ V(c)`, by the
fold with the fuel `rank + 1`.

* `a`: the discount per step
* `ζ`: the exponent
* `p₀`: the precision, the mass of weight 1

The result is a count. -/
noncomputable def n2WeightCount (a ζ p₀ : ℝ) : RoundCountObject ℝ where
  val M πr h s := M.wFold πr h (fun p q x => (p / p₀) ^ (1 - ζ) * (a * q) ^ ζ * x)
    (M.rank s + 1) s

/-- **The recursion of N2-w**, in a model with the laws of the form.

* `a`, `ζ`, `p₀`: as in `n2WeightCount`
* `n`, `St`, `Ar`, `Ah`, `Γ`: the humans, states, actions and goal labels (implicit)
* `M`: the model (implicit)
* `hM`: the laws of the form of `M`
* `πr`: the robot's policy
* `h`: the human
* `s`: the state

The result is the equation of N2-w at `s` with the sum over the successors. -/
theorem n2WeightCount_eq (a ζ p₀ : ℝ) {n : ℕ} {St Ar Ah Γ : Type}
    {M : RoundModel n St Ar Ah Γ ℝ} (hM : M.toRoundForm.WF) (πr : St → FinDist ℝ Ar) (h : Fin n)
    (s : St) :
    (n2WeightCount a ζ p₀).val M πr h s = 1 + ∑ c ∈ M.children s,
      (M.mass c / p₀) ^ (1 - ζ) * (a * M.aimProb πr h s c) ^ ζ *
        (n2WeightCount a ζ p₀).val M πr h c := by
  show M.wFold πr h _ (M.rank s + 1) s = _
  simp only [RoundModel.wFold]
  refine congrArg (1 + ·) (Finset.sum_congr rfl fun c hc => ?_)
  have hr := RoundModel.rank_lt_of_isChild hM (RoundModel.mem_children.1 hc)
  have := RoundModel.wFold_add hM πr h (fun p q x => (p / p₀) ^ (1 - ζ) * (a * q) ^ ζ * x)
    (M.rank c + 1) c (Nat.lt_succ_self _) (M.rank s - (M.rank c + 1))
  rw [show M.rank c + 1 + (M.rank s - (M.rank c + 1)) = M.rank s by omega] at this
  show _ = _ * M.wFold πr h _ (M.rank c + 1) c
  rw [this]

/-- **The domain 𝒟₂ of step G2**: the models of 𝒟₁ (`singletonDagDomain`) whose masses lie in
`(0, 1]`.

It has no parameters; the result is a domain. -/
def weightedDagDomain : RoundDomain ℝ :=
  fun _ _ _ _ _ M => M.SingletonDag ∧ ∀ s, 0 < M.mass s ∧ M.mass s ≤ 1

/-- 𝒟₂ is a part of 𝒟₁.

It has no parameters; the result is `SubDomain weightedDagDomain singletonDagDomain`. -/
theorem weightedDagDomain_sub : SubDomain weightedDagDomain singletonDagDomain :=
  fun _ _ _ _ _ _ hM => hM.1

/-- **The shape of G2 with `W`, `a`, `ζ`**: on 𝒟₂ the count is N2 with the discount `a` and the
exponent `ζ`, the term of each successor multiplied by the factor `W(Ψ(c))` of its mass,
`V(s) = 1 + Σ_c W(Ψ(c)) (a q_c)^ζ V(c)`.

* `V`: the count
* `W`: the factor of the mass
* `a`: the discount per step
* `ζ`: the exponent

The result is that proposition. -/
def G2ShapeWith (V : RoundCountObject ℝ) (W : ℝ → ℝ) (a ζ : ℝ) : Prop :=
  ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar)
    (h : Fin n) (s : St), Adm weightedDagDomain M πr →
    V.val M πr h s = 1 + ∑ c ∈ M.children s,
      W (M.mass c) * (a * M.aimProb πr h s c) ^ ζ * V.val M πr h c

/-- **The shape of G2** (the form in which the note's Section 5.2 states (W2)): on 𝒟₂ the count
is N2 for some `a > 0` and `ζ`, with a factor `W(Ψ(c))` of the mass of each successor, `W ≥ 0`
on `(0, 1]` (`G2ShapeWith`).

* `V`: the count

The result is that proposition. -/
def AxiomG2Shape (V : RoundCountObject ℝ) : Prop :=
  ∃ (W : ℝ → ℝ) (a ζ : ℝ), 0 < a ∧ (∀ p, 0 < p → p ≤ 1 → 0 ≤ W p) ∧ G2ShapeWith V W a ζ

/-- **The compatibility axiom of G2** (the note's Section 5): with equal weights the count is a
count of G1. Some count `V₁` meeting (CN0) to (CN6) on 𝒟₁ equals `V` on the models of 𝒟₂ whose
masses all equal `p₀` (the weights `w = Ψ/p₀` are 1).

* `V`: the count
* `p₀`: the precision

The result is that proposition. -/
def AxiomG2Compat (V : RoundCountObject ℝ) (p₀ : ℝ) : Prop :=
  ∃ V₁ : RoundCountObject ℝ, (AxiomCN0 V₁ singletonDagDomain ∧ AxiomCN1 V₁ singletonDagDomain ∧
    AxiomCN2 V₁ singletonDagDomain ∧ AxiomCN3 V₁ singletonDagDomain ∧
    AxiomCN4 V₁ singletonDagDomain ∧ AxiomCN5 V₁ singletonDagDomain ∧
    AxiomCN6 V₁ singletonDagDomain) ∧
    ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar)
      (h : Fin n) (s : St), Adm weightedDagDomain M πr → (∀ t, M.mass t = p₀) →
      V.val M πr h s = V₁.val M πr h s

/-- **the triples of a state**: the mass, the aim probability and the count of each successor.

* `V`: the count
* `n`, `St`, `Ar`, `Ah`, `Γ`: the humans, states, actions and goal labels (implicit)
* `M`: the model
* `πr`: the robot's policy
* `h`: the human
* `s`: the state

The result is a multiset of triples. -/
noncomputable def childTriples (V : RoundCountObject ℝ) {n : ℕ} {St Ar Ah Γ : Type}
    (M : RoundModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar) (h : Fin n) (s : St) :
    Multiset (ℝ × ℝ × ℝ) :=
  (M.children s).val.map fun c => (M.mass c, M.aimProb πr h s c, V.val M πr h c)

/-- **The count against the triples, as far as the domain realises it**: in some model of `𝒟`,
under some policy, some human has at some state the triples `m` and the count `v`.

* `V`: the count
* `𝒟`: the domain
* `m`: the triples
* `v`: the count

The result is a proposition. -/
def CountRecW (V : RoundCountObject ℝ) (𝒟 : RoundDomain ℝ) (m : Multiset (ℝ × ℝ × ℝ)) (v : ℝ) :
    Prop :=
  ∃ (n : ℕ) (St Ar Ah Γ : Type) (M : RoundModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar)
    (h : Fin n) (s : St), Adm 𝒟 M πr ∧ childTriples V M πr h s = m ∧ V.val M πr h s = v

/-- **The split axiom of G2** (the note's Section 5.2): a successor of mass `p₁ + p₂`, aim
probability `q` and count `x`, split into two of masses `p₁`, `p₂` with the same future (the
count `x`), nature spreading by weight (the aim probabilities `q p_i/(p₁ + p₂)`), leaves the
count, as far as 𝒟₂ realises the two triples.

* `V`: the count

The result is that proposition. -/
def AxiomG2Split (V : RoundCountObject ℝ) : Prop :=
  ∀ (m : Multiset (ℝ × ℝ × ℝ)) (p₁ p₂ q x v v' : ℝ), 0 < p₁ → 0 < p₂ → p₁ + p₂ ≤ 1 → 0 < q →
    q ≤ 1 → CountRecW V weightedDagDomain ((p₁ + p₂, q, x) ::ₘ m) v →
    CountRecW V weightedDagDomain
      ((p₁, q * p₁ / (p₁ + p₂), x) ::ₘ (p₂, q * p₂ / (p₁ + p₂), x) ::ₘ m) v' → v = v'

/-- **the sum over the successors** of a state whose successors are listed by `l`.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the humans, states, actions and goal labels (implicit)
* `M`: the model (implicit)
* `x`: the state (implicit)
* `l`: the list of the successors (implicit)
* `hl`: the successors of `x` are those of `l`, as multisets
* `f`: the term of a successor

The result is `∑ c ∈ M.children x, f c = (l.map f).sum`. -/
theorem sum_children_of_val {n : ℕ} {St Ar Ah Γ : Type} {M : RoundModel n St Ar Ah Γ ℝ} {x : St}
    {l : List St} (hl : (M.children x).val = l) (f : St → ℝ) :
    ∑ c ∈ M.children x, f c = (l.map f).sum := by
  rw [Finset.sum_eq_multiset_sum, hl, Multiset.map_coe, Multiset.sum_coe]

/-- **N2 as a sum over the successors**: `V(s) = 1 + Σ_c (a q_c)^ζ V(c)`.

* `a`: the discount per step
* `ζ`: the exponent
* `n`, `St`, `Ar`, `Ah`, `Γ`: the humans, states, actions and goal labels (implicit)
* `M`: the model (implicit)
* `hM`: the laws of the form of `M`
* `πr`: the robot's policy
* `h`: the human
* `s`: the state

The result is that equation. -/
theorem n2Count_eq_sum (a ζ : ℝ) {n : ℕ} {St Ar Ah Γ : Type} {M : RoundModel n St Ar Ah Γ ℝ}
    (hM : M.toRoundForm.WF) (πr : St → FinDist ℝ Ar) (h : Fin n) (s : St) :
    (n2Count a ζ).val M πr h s = 1 + ∑ c ∈ M.children s,
      (a * M.aimProb πr h s c) ^ ζ * (n2Count a ζ).val M πr h c := by
  rw [n2Count_val a ζ hM, n2Rule, childPairs, Multiset.map_map, Finset.sum_eq_multiset_sum]
  rfl

namespace FinTree

variable {St : Type} [DecidableEq St]

/-- **a tree model with masses**: the model `T.treeModel q` with the weight `Ψ` on the listed
states in place of the counting measure.

* `St`: the states (implicit)
* `[DecidableEq St]`: states are compared
* `T`: the tree
* `q`: the aim probability of each child
* `Ψ`: the mass of each state

The result is a model of the Round domain over ℝ with one human. -/
noncomputable def weightedModel (T : FinTree St) (q Ψ : St → ℝ) :
    RoundModel 1 St Unit (TreeAct St) St ℝ :=
  { T.treeModel q with weight := FinDist.ofFn T.all Ψ }

/-- the masses of a tree model with masses are `Ψ`.

* `St`: the states (implicit)
* `[DecidableEq St]`: states are compared
* `T`: the tree
* `q`: the aim probabilities
* `Ψ`: the masses
* `s`: the state

The result is `(T.weightedModel q Ψ).mass s = Ψ s`. -/
theorem weightedModel_mass (T : FinTree St) (q Ψ : St → ℝ) (s : St) :
    (T.weightedModel q Ψ).mass s = Ψ s := by
  show (FinDist.ofFn T.all Ψ).toFinsupp s = Ψ s
  rw [FinDist.toFinsupp_apply, FinDist.weight_ofFn_nodup _ T.all_nodup]
  simp [T.mem_all s]

/-- the successors of a tree model with masses are the children in the tree.

* `St`: the states (implicit)
* `[DecidableEq St]`: states are compared
* `T`: the tree
* `q`: the aim probabilities
* `Ψ`: the masses
* `x`: the state

The result is `((T.weightedModel q Ψ).children x).val = T.kids x`. -/
theorem weightedModel_children_val (T : FinTree St) (q Ψ : St → ℝ) (x : St) :
    ((T.weightedModel q Ψ).children x).val = (T.kids x : Multiset St) :=
  treeModel_children_val (T := T) (q := q) x

/-- the aim probabilities of a tree model with masses are those of the tree model.

* `St`: the states (implicit)
* `[DecidableEq St]`: states are compared
* `T`: the tree
* `q`: the aim probabilities
* `Ψ`: the masses
* `πr`: the robot's policy
* `h`: the human
* `x`, `c`: the state and the successor

The result is `(T.weightedModel q Ψ).aimProb πr h x c = (T.treeModel q).aimProb πr h x c`. -/
theorem weightedModel_aimProb (T : FinTree St) (q Ψ : St → ℝ) (πr : St → FinDist ℝ Unit)
    (h : Fin 1) (x c : St) :
    (T.weightedModel q Ψ).aimProb πr h x c = (T.treeModel q).aimProb πr h x c := rfl

/-- **a tree model with masses lies in 𝒟₁**: the masses do not enter the laws, the goals or
Assumption T.

* `St`: the states (implicit)
* `[DecidableEq St]`: states are compared
* `T`: the tree (implicit)
* `q`: the aim probabilities (implicit)
* `Ψ`: the masses
* `hq`: the aim probabilities lie in `[0, 1]`

The result is `(T.weightedModel q Ψ).SingletonDag`. -/
theorem weightedModel_singletonDag {T : FinTree St} {q : St → ℝ} (Ψ : St → ℝ)
    (hq : ∀ v, 0 ≤ q v ∧ q v ≤ 1) : (T.weightedModel q Ψ).SingletonDag := by
  obtain ⟨hW, hS, -, hT⟩ := treeModel_singletonTree (T := T) hq
  exact ⟨⟨hW.form, hW.goals_nodup, hW.cond_joint, hW.joint_joint, hW.coverage⟩, hS, hT⟩

/-- **a tree model with masses in `(0, 1]` lies in 𝒟₂**, under `unitPolicy`.

* `St`: the states (implicit)
* `[DecidableEq St]`: states are compared
* `T`: the tree (implicit)
* `q`: the aim probabilities (implicit)
* `Ψ`: the masses (implicit)
* `hq`: the aim probabilities lie in `[0, 1]`
* `hΨ`: the masses lie in `(0, 1]`

The result is `Adm weightedDagDomain (T.weightedModel q Ψ) unitPolicy`. -/
theorem weightedModel_adm {T : FinTree St} {q Ψ : St → ℝ} (hq : ∀ v, 0 ≤ q v ∧ q v ≤ 1)
    (hΨ : ∀ s, 0 < Ψ s ∧ Ψ s ≤ 1) :
    Adm weightedDagDomain (T.weightedModel q Ψ) unitPolicy :=
  ⟨⟨weightedModel_singletonDag Ψ hq, fun s => by rw [weightedModel_mass]; exact hΨ s⟩,
    unitPolicy_isPolicy _ fun _ => rfl⟩

/-- **a recursion in a tree model with masses, over the children**: a count with
`V(x) = 1 + Σ_c G(Ψ(c), q_c, V(c))` at `x` is `1` plus the sum over the children of `x` in the
tree.

* `St`: the states (implicit)
* `[DecidableEq St]`: states are compared
* `V`: the count (implicit)
* `T`: the tree (implicit)
* `q`: the aim probabilities (implicit)
* `Ψ`: the masses (implicit)
* `G`: the term of a successor
* `x`: the state
* `hV`: the recursion at `x`

The result is `V(x) = 1 + Σ_{c ∈ T.kids x} G(Ψ c, q_c, V(c))`, with the aim probabilities of the
tree model. -/
theorem weightedModel_rec {V : RoundCountObject ℝ} {T : FinTree St} {q Ψ : St → ℝ}
    (G : ℝ → ℝ → ℝ → ℝ) (x : St)
    (hV : V.val (T.weightedModel q Ψ) unitPolicy 0 x = 1 + ∑ c ∈ (T.weightedModel q Ψ).children x,
      G ((T.weightedModel q Ψ).mass c) ((T.weightedModel q Ψ).aimProb unitPolicy 0 x c)
        (V.val (T.weightedModel q Ψ) unitPolicy 0 c)) :
    V.val (T.weightedModel q Ψ) unitPolicy 0 x = 1 + ((T.kids x).map fun c =>
      G (Ψ c) ((T.treeModel q).aimProb unitPolicy 0 x c)
        (V.val (T.weightedModel q Ψ) unitPolicy 0 c)).sum := by
  rw [hV, sum_children_of_val (weightedModel_children_val T q Ψ x)]
  simp only [weightedModel_mass, weightedModel_aimProb]

end FinTree

/-- **the chain `0 → 1` with masses**: a count with a recursion `1 + Σ_c G(Ψ(c), q_c, V(c))`
is `1` at the leaf and `1 + G(Ψ(1), 1, 1)` at the root, whose only child is reached surely.

* `V`: the count (implicit)
* `q`: the aim probabilities (implicit)
* `Ψ`: the masses (implicit)
* `G`: the term of a successor
* `hV`: the recursion at every state

The result is the values at the root and at the leaf. -/
theorem stepTree_weighted_val {V : RoundCountObject ℝ} {q Ψ : Fin 2 → ℝ} (G : ℝ → ℝ → ℝ → ℝ)
    (hV : ∀ x, V.val (stepTree.weightedModel q Ψ) unitPolicy 0 x = 1 +
      ∑ c ∈ (stepTree.weightedModel q Ψ).children x,
        G ((stepTree.weightedModel q Ψ).mass c)
          ((stepTree.weightedModel q Ψ).aimProb unitPolicy 0 x c)
          (V.val (stepTree.weightedModel q Ψ) unitPolicy 0 c)) :
    V.val (stepTree.weightedModel q Ψ) unitPolicy 0 0 = 1 + G (Ψ 1) 1 1 ∧
      V.val (stepTree.weightedModel q Ψ) unitPolicy 0 1 = 1 := by
  have hπ : IsPolicy (stepTree.treeModel q).robotMenu (unitPolicy (K := ℝ)) :=
    unitPolicy_isPolicy _ fun _ => rfl
  have e1 := FinTree.weightedModel_rec G 1 (hV 1)
  rw [show stepTree.kids 1 = [] by decide] at e1
  simp only [List.map_nil, List.sum_nil, add_zero] at e1
  refine ⟨?_, e1⟩
  rw [FinTree.weightedModel_rec G 0 (hV 0), show stepTree.kids 0 = [1] by decide]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [FinTree.treeModel_aimProb_of_only hπ 0 (show stepTree.par 1 = some 0 from rfl)
      (by decide), e1]
  simp

/-- **the cherry `0 → 1, 2` with masses**: a count with a recursion `1 + Σ_c G(Ψ(c), q_c, V(c))`
is `1` at the leaves and `1 + G(Ψ(1), q 1, 1) + G(Ψ(2), q 2, 1)` at the root.

* `V`: the count (implicit)
* `q`: the aim probabilities (implicit)
* `Ψ`: the masses (implicit)
* `G`: the term of a successor
* `hV`: the recursion at every state

The result is the value at the root. -/
theorem cherryTree_weighted_val {V : RoundCountObject ℝ} {q Ψ : Fin 3 → ℝ}
    (G : ℝ → ℝ → ℝ → ℝ)
    (hV : ∀ x, V.val (cherryTree.weightedModel q Ψ) unitPolicy 0 x = 1 +
      ∑ c ∈ (cherryTree.weightedModel q Ψ).children x,
        G ((cherryTree.weightedModel q Ψ).mass c)
          ((cherryTree.weightedModel q Ψ).aimProb unitPolicy 0 x c)
          (V.val (cherryTree.weightedModel q Ψ) unitPolicy 0 c)) :
    V.val (cherryTree.weightedModel q Ψ) unitPolicy 0 0 = 1 + G (Ψ 1) (q 1) 1 + G (Ψ 2) (q 2) 1 ∧
      V.val (cherryTree.weightedModel q Ψ) unitPolicy 0 1 = 1 ∧
      V.val (cherryTree.weightedModel q Ψ) unitPolicy 0 2 = 1 := by
  have hπ : IsPolicy (cherryTree.treeModel q).robotMenu (unitPolicy (K := ℝ)) :=
    unitPolicy_isPolicy _ fun _ => rfl
  have e1 := FinTree.weightedModel_rec G 1 (hV 1)
  have e2 := FinTree.weightedModel_rec G 2 (hV 2)
  rw [show cherryTree.kids 1 = [] by decide] at e1
  rw [show cherryTree.kids 2 = [] by decide] at e2
  simp only [List.map_nil, List.sum_nil, add_zero] at e1 e2
  refine ⟨?_, e1, e2⟩
  rw [FinTree.weightedModel_rec G 0 (hV 0), show cherryTree.kids 0 = [1, 2] by decide]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [FinTree.treeModel_aimProb_of_sibling hπ 0 (show cherryTree.par 1 = some 0 from rfl)
      ⟨2, rfl, by decide⟩,
    FinTree.treeModel_aimProb_of_sibling hπ 0 (show cherryTree.par 2 = some 0 from rfl)
      ⟨1, rfl, by decide⟩, e1, e2]
  ring

/-- **the triples of a tree model with masses**: the mass, the aim probability of the tree model
and the count of each child, listed in the order of the children.

* `St`: the states (implicit)
* `[DecidableEq St]`: states are compared
* `V`: the count
* `T`: the tree
* `q`: the aim probabilities
* `Ψ`: the masses
* `x`: the state

The result is that equation of multisets. -/
theorem FinTree.weightedModel_childTriples {St : Type} [DecidableEq St] (V : RoundCountObject ℝ)
    (T : FinTree St) (q Ψ : St → ℝ) (x : St) :
    childTriples V (T.weightedModel q Ψ) unitPolicy 0 x = (((T.kids x).map fun c =>
      (Ψ c, (T.treeModel q).aimProb unitPolicy 0 x c,
        V.val (T.weightedModel q Ψ) unitPolicy 0 c) : List (ℝ × ℝ × ℝ)) : Multiset _) := by
  rw [childTriples, FinTree.weightedModel_children_val, Multiset.map_coe]
  simp only [FinTree.weightedModel_mass, FinTree.weightedModel_aimProb]

/-- **The split is (W2) for two parts** (the note's Section 5.2): a count with the shape of G2
with `W`, `a > 0` and `ζ` that meets the split axiom of G2 gives the binary (W2) for `W`. The two
sides are realised at the roots of the chain `0 → 1` with the masses `1, p₁ + p₂` (the child is
reached surely) and of the cherry `0 → 1, 2` with the masses `1, p₁, p₂` (the children reached
with `p_i/(p₁ + p₂)`), the leaves of count 1; `a^ζ` cancels and `q^ζ` factors out.

* `V`: the count (implicit)
* `W`: the factor of the mass (implicit)
* `a`, `ζ`: the discount and the exponent (implicit)
* `ha`: `0 < a`
* `hV`: the shape of G2 with `W`, `a`, `ζ`
* `hS`: the split axiom of G2

The result is `AxiomW2Binary ζ W`. -/
theorem axiomW2Binary_of_split {V : RoundCountObject ℝ} {W : ℝ → ℝ} {a ζ : ℝ} (ha : 0 < a)
    (hV : G2ShapeWith V W a ζ) (hS : AxiomG2Split V) : AxiomW2Binary ζ W := by
  intro p₁ p₂ q hp₁ hp₂ hp hq0 hq1
  have hp0 : 0 < p₁ + p₂ := by linarith
  have hr₁ : 0 ≤ 1 * p₁ / (p₁ + p₂) ∧ 1 * p₁ / (p₁ + p₂) ≤ 1 :=
    ⟨by positivity, by rw [div_le_one hp0]; linarith⟩
  have hr₂ : 0 ≤ 1 * p₂ / (p₁ + p₂) ∧ 1 * p₂ / (p₁ + p₂) ≤ 1 :=
    ⟨by positivity, by rw [div_le_one hp0]; linarith⟩
  -- the chain `0 → 1` with the masses `1, p₁ + p₂`
  have hΨ₀ : ∀ v : Fin 2,
      0 < (![1, p₁ + p₂] : Fin 2 → ℝ) v ∧ (![1, p₁ + p₂] : Fin 2 → ℝ) v ≤ 1 := by
    intro v
    fin_cases v
    · exact ⟨one_pos, le_rfl⟩
    · exact ⟨hp0, hp⟩
  have hA₀ := FinTree.weightedModel_adm (T := stepTree) (q := fun _ => 1)
    (fun _ => ⟨zero_le_one, le_rfl⟩) hΨ₀
  obtain ⟨e₀, e₀₁⟩ := stepTree_weighted_val (fun p q x => W p * (a * q) ^ ζ * x)
    fun x => hV _ _ _ x hA₀
  have hπ₀ : IsPolicy (stepTree.treeModel fun _ => 1).robotMenu (unitPolicy (K := ℝ)) :=
    unitPolicy_isPolicy _ fun _ => rfl
  have ht₀ : childTriples V (stepTree.weightedModel (fun _ => 1) ![1, p₁ + p₂]) unitPolicy 0 0 =
      (p₁ + p₂, 1, 1) ::ₘ 0 := by
    rw [FinTree.weightedModel_childTriples, show stepTree.kids 0 = [1] by decide, List.map_cons,
      List.map_nil, FinTree.treeModel_aimProb_of_only hπ₀ 0 (show stepTree.par 1 = some 0 from rfl)
        (by decide), e₀₁]
    rfl
  -- the cherry `0 → 1, 2` with the masses `1, p₁, p₂`
  have hq₁ : ∀ v : Fin 3, 0 ≤ (![0, 1 * p₁ / (p₁ + p₂), 1 * p₂ / (p₁ + p₂)] : Fin 3 → ℝ) v ∧
      (![0, 1 * p₁ / (p₁ + p₂), 1 * p₂ / (p₁ + p₂)] : Fin 3 → ℝ) v ≤ 1 := by
    intro v
    fin_cases v
    · exact ⟨le_rfl, zero_le_one⟩
    · exact hr₁
    · exact hr₂
  have hΨ₁ : ∀ v : Fin 3, 0 < (![1, p₁, p₂] : Fin 3 → ℝ) v ∧ (![1, p₁, p₂] : Fin 3 → ℝ) v ≤ 1 := by
    intro v
    fin_cases v
    · exact ⟨one_pos, le_rfl⟩
    · exact ⟨hp₁, by simp; linarith⟩
    · exact ⟨hp₂, by simp; linarith⟩
  have hA₁ := FinTree.weightedModel_adm (T := cherryTree) hq₁ hΨ₁
  obtain ⟨e₁, e₁₁, e₁₂⟩ := cherryTree_weighted_val (fun p q x => W p * (a * q) ^ ζ * x)
    fun x => hV _ _ _ x hA₁
  have hπ₁ : IsPolicy (cherryTree.treeModel
      ![0, 1 * p₁ / (p₁ + p₂), 1 * p₂ / (p₁ + p₂)]).robotMenu (unitPolicy (K := ℝ)) :=
    unitPolicy_isPolicy _ fun _ => rfl
  have ht₁ : childTriples V (cherryTree.weightedModel ![0, 1 * p₁ / (p₁ + p₂),
      1 * p₂ / (p₁ + p₂)] ![1, p₁, p₂]) unitPolicy 0 0 =
      (p₁, 1 * p₁ / (p₁ + p₂), 1) ::ₘ (p₂, 1 * p₂ / (p₁ + p₂), 1) ::ₘ 0 := by
    rw [FinTree.weightedModel_childTriples, show cherryTree.kids 0 = [1, 2] by decide,
      List.map_cons, List.map_cons, List.map_nil,
      FinTree.treeModel_aimProb_of_sibling hπ₁ 0 (show cherryTree.par 1 = some 0 from rfl)
        ⟨2, rfl, by decide⟩,
      FinTree.treeModel_aimProb_of_sibling hπ₁ 0 (show cherryTree.par 2 = some 0 from rfl)
        ⟨1, rfl, by decide⟩, e₁₁, e₁₂]
    rfl
  have hsplit := hS 0 p₁ p₂ 1 1 _ _ hp₁ hp₂ hp one_pos le_rfl
    ⟨1, Fin 2, Unit, TreeAct (Fin 2), Fin 2, _, unitPolicy, 0, 0, hA₀, ht₀, rfl⟩
    ⟨1, Fin 3, Unit, TreeAct (Fin 3), Fin 3, _, unitPolicy, 0, 0, hA₁, ht₁, rfl⟩
  have e₀' : V.val (stepTree.weightedModel (fun _ => 1) ![1, p₁ + p₂]) unitPolicy 0 0 =
      1 + W (p₁ + p₂) * (a * 1) ^ ζ * 1 := e₀
  have e₁' : V.val (cherryTree.weightedModel ![0, 1 * p₁ / (p₁ + p₂), 1 * p₂ / (p₁ + p₂)]
      ![1, p₁, p₂]) unitPolicy 0 0 = 1 + W p₁ * (a * (1 * p₁ / (p₁ + p₂))) ^ ζ * 1 +
        W p₂ * (a * (1 * p₂ / (p₁ + p₂))) ^ ζ * 1 := e₁
  rw [e₀', e₁'] at hsplit
  simp only [mul_one] at hsplit
  rw [Real.mul_rpow ha.le hr₁.1, Real.mul_rpow ha.le hr₂.1] at hsplit
  have hapos : 0 < a ^ ζ := Real.rpow_pos_of_pos ha ζ
  have key : W (p₁ + p₂) = W p₁ * (1 * p₁ / (p₁ + p₂)) ^ ζ + W p₂ * (1 * p₂ / (p₁ + p₂)) ^ ζ := by
    apply mul_left_cancel₀ hapos.ne'
    linear_combination hsplit
  have f₁ : (q * p₁ / (p₁ + p₂)) ^ ζ = q ^ ζ * (1 * p₁ / (p₁ + p₂)) ^ ζ := by
    rw [← Real.mul_rpow hq0.le hr₁.1]
    ring_nf
  have f₂ : (q * p₂ / (p₁ + p₂)) ^ ζ = q ^ ζ * (1 * p₂ / (p₁ + p₂)) ^ ζ := by
    rw [← Real.mul_rpow hq0.le hr₂.1]
    ring_nf
  rw [f₁, f₂, key]
  ring

/-- **N2-w with equal masses is N2** (the note's Section 5.2): in a model whose masses all equal
`p₀ ≠ 0`, `n2WeightCount a ζ p₀` is `n2Count a ζ`.

* `a`, `ζ`: the discount and the exponent
* `p₀`: the precision (implicit)
* `h0`: `p₀ ≠ 0`
* `n`, `St`, `Ar`, `Ah`, `Γ`: the humans, states, actions and goal labels (implicit)
* `M`: the model (implicit)
* `hM`: the laws of the form of `M`
* `hm`: every mass is `p₀`
* `πr`: the robot's policy
* `h`: the human
* `s`: the state

The result is `(n2WeightCount a ζ p₀).val M πr h s = (n2Count a ζ).val M πr h s`. -/
theorem n2WeightCount_unit (a ζ : ℝ) {p₀ : ℝ} (h0 : p₀ ≠ 0) {n : ℕ} {St Ar Ah Γ : Type}
    {M : RoundModel n St Ar Ah Γ ℝ} (hM : M.toRoundForm.WF) (hm : ∀ t, M.mass t = p₀)
    (πr : St → FinDist ℝ Ar) (h : Fin n) (s : St) :
    (n2WeightCount a ζ p₀).val M πr h s = (n2Count a ζ).val M πr h s := by
  suffices ∀ k s, M.rank s < k →
      (n2WeightCount a ζ p₀).val M πr h s = (n2Count a ζ).val M πr h s from
    this _ s (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => intro s hs; omega
  | succ k ih =>
    intro s hs
    rw [n2WeightCount_eq a ζ p₀ hM, n2Count_eq_sum a ζ hM]
    refine congrArg (1 + ·) (Finset.sum_congr rfl fun c hc => ?_)
    have hr := RoundModel.rank_lt_of_isChild hM (RoundModel.mem_children.1 hc)
    rw [hm c, div_self h0, Real.one_rpow, one_mul, ih c (by omega)]

/-- **N2-w has the shape of G2**, with `W(p) = (p/p₀)^(1−ζ)`, for `a > 0` and `p₀ > 0`.

* `a`, `ζ`, `p₀`: as in `n2WeightCount` (implicit)
* `ha`: `0 < a`
* `h0`: `0 < p₀`

The result is `AxiomG2Shape (n2WeightCount a ζ p₀)`. -/
theorem n2WeightCount_shape {a ζ p₀ : ℝ} (ha : 0 < a) (h0 : 0 < p₀) :
    AxiomG2Shape (n2WeightCount a ζ p₀) :=
  ⟨fun p => (p / p₀) ^ (1 - ζ), a, ζ, ha,
    fun _ hp _ => Real.rpow_nonneg (div_nonneg hp.le h0.le) _,
    fun _ πr h s hA => n2WeightCount_eq a ζ p₀ hA.1.1.1.form πr h s⟩

/-- **N2-w meets the compatibility axiom of G2**, with `V₁ = n2Count a ζ` (`n2Count_axioms`,
`n2WeightCount_unit`), for `a, ζ, p₀ > 0`.

* `a`, `ζ`, `p₀`: as in `n2WeightCount` (implicit)
* `ha`: `0 < a`
* `hζ`: `0 < ζ`
* `h0`: `0 < p₀`

The result is `AxiomG2Compat (n2WeightCount a ζ p₀) p₀`. -/
theorem n2WeightCount_compat {a ζ p₀ : ℝ} (ha : 0 < a) (hζ : 0 < ζ) (h0 : 0 < p₀) :
    AxiomG2Compat (n2WeightCount a ζ p₀) p₀ :=
  ⟨n2Count a ζ, n2Count_axioms ha hζ singletonDagDomain_sub,
    fun _ πr h s hA hm => n2WeightCount_unit a ζ h0.ne' hA.1.1.1.form hm πr h s⟩

/-- **N2-w from the triples**: the count is `1` plus the sum of `(p/p₀)^(1−ζ) (a q)^ζ x` over the
triples `(p, q, x)` of the state.

* `a`, `ζ`, `p₀`: as in `n2WeightCount`
* `n`, `St`, `Ar`, `Ah`, `Γ`: the humans, states, actions and goal labels (implicit)
* `M`: the model (implicit)
* `hM`: the laws of the form of `M`
* `πr`: the robot's policy
* `h`: the human
* `s`: the state

The result is that equation. -/
theorem n2WeightCount_eq_triples (a ζ p₀ : ℝ) {n : ℕ} {St Ar Ah Γ : Type}
    {M : RoundModel n St Ar Ah Γ ℝ} (hM : M.toRoundForm.WF) (πr : St → FinDist ℝ Ar) (h : Fin n)
    (s : St) :
    (n2WeightCount a ζ p₀).val M πr h s = 1 + ((childTriples (n2WeightCount a ζ p₀) M πr h s).map
      fun t => (t.1 / p₀) ^ (1 - ζ) * (a * t.2.1) ^ ζ * t.2.2).sum := by
  rw [n2WeightCount_eq a ζ p₀ hM, childTriples, Multiset.map_map, Finset.sum_eq_multiset_sum]
  rfl

/-- **N2-w meets the split axiom of G2**, for `a ≥ 0` and `p₀ > 0`: the count is a function of
the triples (`n2WeightCount_eq_triples`), and the term of the split successor is the sum of the
terms of its parts by (W2) for `(p/p₀)^(1−ζ)` (`weightTheorem_necessity`).

* `a`, `ζ`, `p₀`: as in `n2WeightCount` (implicit)
* `ha`: `0 ≤ a`
* `h0`: `0 < p₀`

The result is `AxiomG2Split (n2WeightCount a ζ p₀)`. -/
theorem n2WeightCount_split {a ζ p₀ : ℝ} (ha : 0 ≤ a) (h0 : 0 < p₀) :
    AxiomG2Split (n2WeightCount a ζ p₀) := by
  rintro m p₁ p₂ q x v v' hp₁ hp₂ hp hq0 hq1 ⟨n, St, Ar, Ah, Γ, M, πr, h, s, hA, hm, rfl⟩
    ⟨n', St', Ar', Ah', Γ', M', πr', h', s', hA', hm', rfl⟩
  rw [n2WeightCount_eq_triples a ζ p₀ hA.1.1.1.form, hm,
    n2WeightCount_eq_triples a ζ p₀ hA'.1.1.1.form, hm']
  simp only [Multiset.map_cons, Multiset.sum_cons]
  have hW := (axiomW2_iff_binary ζ _).1 (weightTheorem_necessity ζ p₀ h0).2.2 p₁ p₂ q hp₁ hp₂
    hp hq0 hq1
  have hp0 : 0 < p₁ + p₂ := by linarith
  rw [Real.mul_rpow ha hq0.le, Real.mul_rpow ha (by positivity),
    Real.mul_rpow ha (by positivity)]
  linear_combination a ^ ζ * x * hW

/-- **The characterisation on 𝒟₂** (step G2, the note's Section 5.2): a count that meets the
compatibility axiom of G2 with the precision `p₀ ∈ (0, 1]`, the shape of G2 and the split axiom
of G2 is N2-w on 𝒟₂ for some `a, ζ > 0`,
`V(s) = 1 + Σ_c (Ψ(c)/p₀)^(1−ζ) (a q_c)^ζ V(c)` (`n2WeightCount`).

**Status**: proved in Lean (`firstTheoremCountWeighted`).

The result is the proposition. -/
def FirstTheoremCountWeighted : Prop :=
  ∀ (V : RoundCountObject ℝ) (p₀ : ℝ), 0 < p₀ → p₀ ≤ 1 → AxiomG2Compat V p₀ →
    AxiomG2Shape V → AxiomG2Split V →
    ∃ a ζ : ℝ, 0 < a ∧ 0 < ζ ∧
      ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar)
        (h : Fin n) (s : St), Adm weightedDagDomain M πr →
        V.val M πr h s = (n2WeightCount a ζ p₀).val M πr h s

/-- `FirstTheoremCountWeighted` holds. By the compatibility axiom and `firstTheoremCountGraphN2`
the count is N2 with some `a₁, ζ₁ > 0` on the models of 𝒟₂ with equal masses `p₀`; on the cherry
with equal masses and equal aim probabilities `t` the shape gives
`W(p₀) (a t)^ζ = (a₁ t)^ζ₁` for `t ∈ [0, 1]`, so `W(p₀) > 0` and `ζ = ζ₁` (at `t = 1, ½`). The
split gives (W2) for `W` (`axiomW2Binary_of_split`), hence for `W / W(p₀)`, which meets (W1);
`weightTheorem_binary` gives `W(p) = W(p₀) (p/p₀)^(1−ζ)` on `(0, 1]`, and an induction on the rank
gives N2-w with `a₁` and `ζ`.

The result is `FirstTheoremCountWeighted`. -/
theorem firstTheoremCountWeighted : FirstTheoremCountWeighted := by
  rintro V p₀ h0 h1 ⟨V₁, ⟨c0, c1, c2, c3, c4, c5, c6⟩, hC⟩ ⟨W, a, ζ, ha, hWnn, hV⟩ hS
  obtain ⟨a₁, ζ₁, ha₁, hζ₁, hV₁⟩ := firstTheoremCountGraphN2 V₁ c0 c1 c2 c3 c4 c5 c6
  -- the cherry with equal masses `p₀` and equal aim probabilities `t`
  have hcmp : ∀ t, 0 ≤ t → t ≤ 1 → W p₀ * (a * t) ^ ζ = (a₁ * t) ^ ζ₁ := by
    intro t ht0 ht1
    have hA := FinTree.weightedModel_adm (T := cherryTree) (q := fun _ => t) (Ψ := fun _ => p₀)
      (fun _ => ⟨ht0, ht1⟩) (fun _ => ⟨h0, h1⟩)
    have hN : ∀ x, V.val (cherryTree.weightedModel (fun _ => t) fun _ => p₀) unitPolicy 0 x =
        (n2Count a₁ ζ₁).val (cherryTree.weightedModel (fun _ => t) fun _ => p₀) unitPolicy 0 x :=
      fun x => (hC _ _ _ x hA (FinTree.weightedModel_mass _ _ _)).trans
        (hV₁ _ _ _ x ⟨weightedDagDomain_sub _ hA.1, hA.2⟩)
    obtain ⟨e, -, -⟩ := cherryTree_weighted_val (fun p q x => W p * (a * q) ^ ζ * x)
      fun x => hV _ _ _ x hA
    obtain ⟨f, -, -⟩ := cherryTree_weighted_val (V := n2Count a₁ ζ₁)
      (fun _ q x => (a₁ * q) ^ ζ₁ * x) fun x => n2Count_eq_sum a₁ ζ₁ hA.1.1.1.form _ _ x
    rw [hN] at e
    simp only [mul_one] at e f
    linarith
  have hapos : 0 < a ^ ζ := Real.rpow_pos_of_pos ha ζ
  have hW0 : W p₀ * a ^ ζ = a₁ ^ ζ₁ := by simpa using hcmp 1 zero_le_one le_rfl
  have hWpos : 0 < W p₀ := by
    rw [eq_div_of_mul_eq hapos.ne' hW0]
    exact div_pos (Real.rpow_pos_of_pos ha₁ ζ₁) hapos
  have hζ : ζ = ζ₁ := by
    have h2 := hcmp (1 / 2) (by norm_num) (by norm_num)
    rw [Real.mul_rpow ha.le (by norm_num), Real.mul_rpow ha₁.le (by norm_num), ← mul_assoc,
      hW0] at h2
    have h3 : ((1 : ℝ) / 2) ^ ζ = (1 / 2) ^ ζ₁ :=
      mul_left_cancel₀ (Real.rpow_pos_of_pos ha₁ ζ₁).ne' h2
    have h4 := congrArg Real.log h3
    rw [Real.log_rpow (by norm_num), Real.log_rpow (by norm_num)] at h4
    exact mul_right_cancel₀ (Real.log_neg (by norm_num) (by norm_num)).ne h4
  rw [← hζ] at hcmp hζ₁
  -- the weight
  have hW2 := axiomW2Binary_of_split ha hV hS
  have hform : ∀ p, 0 < p → p ≤ 1 → W p = W p₀ * (p / p₀) ^ (1 - ζ) := by
    intro p hp hp1
    have hW2' : AxiomW2Binary ζ fun p => W p / W p₀ := by
      intro p₁ p₂ q b1 b2 b3 b4 b5
      beta_reduce
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
        hW2 p₁ p₂ q b1 b2 b3 b4 b5]
    have := weightTheorem_binary ζ p₀ (fun p => W p / W p₀) h0 h1
      (fun p hp hp1 => div_nonneg (hWnn p hp hp1) hWpos.le) (div_self hWpos.ne') hW2' p hp hp1
    rw [← this]
    field_simp
  refine ⟨a₁, ζ, ha₁, hζ₁, fun M πr h s hA => ?_⟩
  have hM : M.WF := hA.1.1.1
  suffices ∀ k s, M.rank s < k → V.val M πr h s = (n2WeightCount a₁ ζ p₀).val M πr h s from
    this _ s (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => intro s hs; omega
  | succ k ih =>
    intro s hs
    rw [hV M πr h s hA, n2WeightCount_eq a₁ ζ p₀ hM.form]
    refine congrArg (1 + ·) (Finset.sum_congr rfl fun c hc => ?_)
    have hcc := RoundModel.mem_children.1 hc
    have hr := RoundModel.rank_lt_of_isChild hM.form hcc
    have hm := hA.1.2 c
    have hq0 := RoundModel.aimProb_nonneg hM hA.2 (h := h) hcc
    have hq1 := RoundModel.aimProb_le_one hM hA.2 (h := h) (c := c) hcc.1
    rw [ih c (by omega), hform _ hm.1 hm.2, ← hcmp _ hq0 hq1]
    ring

/-- **The reading in which the root term carries the weight** (the note's Section 5.2, [open]):
each goal `{t}` is weighted by `W(Ψ(t))` alone, `V(s) = W(Ψ(s)) + Σ_c (a q_c)^ζ V(c)`, so the
term of a successor of mass `p` with the count `R` below it is `(a q)^ζ (W(p) + R)`. The split of
the successor into two of masses `p₁`, `p₂` with the same future `R` (shared successors, as on
graphs), reached with `q p_i/(p₁ + p₂)`, leaves the term.

* `a`: the discount per step
* `ζ`: the exponent
* `W`: the weight of a goal from its mass

The result is that proposition. -/
def RootWeightSplit (a ζ : ℝ) (W : ℝ → ℝ) : Prop :=
  ∀ p₁ p₂ q R : ℝ, 0 < p₁ → 0 < p₂ → p₁ + p₂ ≤ 1 → 0 < q → q ≤ 1 → 0 ≤ R →
    (a * q) ^ ζ * (W (p₁ + p₂) + R) = (a * (q * p₁ / (p₁ + p₂))) ^ ζ * (W p₁ + R) +
      (a * (q * p₂ / (p₁ + p₂))) ^ ζ * (W p₂ + R)

/-- **The root term cannot carry the weight unless `ζ = 1`**: with a shared future the reading
of `RootWeightSplit` counts the future `(p₁/p)^ζ + (p₂/p)^ζ` times, which is 1 for `ζ = 1` only.

* `a`, `ζ`: the discount and the exponent (implicit)
* `W`: the weight (implicit)
* `ha`: `0 < a`
* `hR`: `RootWeightSplit a ζ W`

The result is `ζ = 1`. -/
theorem rootWeightSplit_exponent {a ζ : ℝ} {W : ℝ → ℝ} (ha : 0 < a)
    (hR : RootWeightSplit a ζ W) : ζ = 1 := by
  have e0 := hR (1 / 2) (1 / 2) 1 0 (by norm_num) (by norm_num) (by norm_num) one_pos le_rfl le_rfl
  have e1 := hR (1 / 2) (1 / 2) 1 1 (by norm_num) (by norm_num) (by norm_num) one_pos le_rfl
    zero_le_one
  norm_num at e0 e1
  have hsum : a ^ ζ = 2 * (a * (1 / 2)) ^ ζ := by linear_combination e1 - e0
  rw [Real.mul_rpow ha.le (by norm_num)] at hsum
  have hapos : 0 < a ^ ζ := Real.rpow_pos_of_pos ha ζ
  have h3 : ((1 : ℝ) / 2) ^ ζ = (1 / 2) ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    apply mul_left_cancel₀ hapos.ne'
    linear_combination -hsum / 2
  have h4 := congrArg Real.log h3
  rw [Real.log_rpow (by norm_num), Real.log_rpow (by norm_num)] at h4
  exact mul_right_cancel₀ (Real.log_neg (by norm_num) (by norm_num)).ne h4

/-- the reading of `RootWeightSplit` is not empty: at `ζ = 1` a constant weight meets it.

* `a`: the discount per step
* `w`: the constant weight

The result is `RootWeightSplit a 1 (fun _ => w)`. -/
theorem rootWeightSplit_const (a w : ℝ) : RootWeightSplit a 1 fun _ => w := by
  intro p₁ p₂ q R hp₁ hp₂ _ _ _ _
  have hp0 : p₁ + p₂ ≠ 0 := by positivity
  simp only [Real.rpow_one]
  field_simp

end SafeAgents

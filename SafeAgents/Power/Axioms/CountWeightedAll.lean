import SafeAgents.Power.Axioms.CountWeightedAx

/-!
# Step G2 with the compatibility at every mass

The claim `FirstTheoremCountWeightedAll` of `SafeAgents/Power/Axioms/CountWeightedAx.lean` (the
note's Section 5.2, ruling 112): the compatibility at every mass (`AxiomG2CompatAll`), the split
of G2, (CN0) on 𝒟₂ and the readings on the triples give N2-w on 𝒟₂. It holds
(`firstTheoremCountWeightedAll`), and (CW4) and (CW6) are not needed
(`countWeighted_of_compatAll`).

* **The counts at equal masses** (`CountN2Family`): at every mass `p ∈ (0, 1]` the count of G1
  that the compatibility gives is N2 with some `A(p), Z(p) > 0` (`firstTheoremCountGraphN2`,
  `countN2Family_of_compatAll`).
* **Realisation** in two-level tree models with masses (`twoMass`; the weighted analogue of
  `countReal_gen`): every family of at least two triples `(p, q, x)` with `p ∈ (0, 1]`,
  `q ∈ [0, 1]` and `x ≥ 1` (`TripleIn`) is realised on 𝒟₂ (`twoW_real`, `countRecW_real`). Below
  each child hang leaves of its own mass, so that (CW1) and the N2 count at that mass give the
  child the count `x` (`twoW_child_val`).
* **The local rule** (`localRuleW_of`): with (CW2) and (CW3) the count on 𝒟₂ is
  `1 + Σ_c (A(Ψ(c)) q_c)^Z(Ψ(c)) V(c)` (`termW`). A triple `t` of mass `p` beside the triple
  `(p, 0, 1)` is realised with all masses `p` (`countRecW_pure`); the rest is the decomposition
  of G1 read on the triples (`countRecW_decomp`, `countRecW_eval`).
* **The exponent** (`exponentW_const`): the split at `q = 1, ½, ¼` (`termW_split`) makes `Z`
  constant (`three_point_eq`, `exponentW_split`). The count then has the shape of G2 with
  `W(p) = A(p)^ζ` and `a = 1`, and `firstTheoremCountWeighted` gives N2-w.

N2-w meets the hypotheses (`n2WeightCount_compatAll`, `n2WeightCount_split`,
`n2WeightCount_axiomsW`), so the theorem is not empty.

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

/-! ### The counts at equal masses -/

/-- **A family of N2 counts at equal masses**: for every `p ∈ (0, 1]`, `A p > 0`, `Z p > 0`, and
on the models of 𝒟₂ whose masses all equal `p` the count is `n2Count (A p) (Z p)`.

* `V`: the count
* `A`, `Z`: the discount and the exponent at each mass

The result is a proposition. -/
def CountN2Family (V : RoundCountObject ℝ) (A Z : ℝ → ℝ) : Prop :=
  ∀ p : ℝ, 0 < p → p ≤ 1 → 0 < A p ∧ 0 < Z p ∧
    ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar)
      (h : Fin n) (s : St), Adm weightedDagDomain M πr → (∀ t, M.mass t = p) →
      V.val M πr h s = (n2Count (A p) (Z p)).val M πr h s

/-- **The compatibility at every mass gives a family of N2 counts**: at each mass `p ∈ (0, 1]`
the count of G1 is N2 (`firstTheoremCountGraphN2`).

* `V`: the count (implicit)
* `hC`: the compatibility at every mass

The result is `∃ A Z, CountN2Family V A Z`. -/
theorem countN2Family_of_compatAll {V : RoundCountObject ℝ} (hC : AxiomG2CompatAll V) :
    ∃ A Z : ℝ → ℝ, CountN2Family V A Z := by
  have : ∀ p : ℝ, ∃ a ζ : ℝ, 0 < p → p ≤ 1 → 0 < a ∧ 0 < ζ ∧
      ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar)
        (h : Fin n) (s : St), Adm weightedDagDomain M πr → (∀ t, M.mass t = p) →
        V.val M πr h s = (n2Count a ζ).val M πr h s := by
    intro p
    by_cases hp : 0 < p ∧ p ≤ 1
    · obtain ⟨V₁, ⟨c0, c1, c2, c3, c4, c5, c6⟩, hV₁⟩ := hC p hp.1 hp.2
      obtain ⟨a, ζ, ha, hζ, hN⟩ := firstTheoremCountGraphN2 V₁ c0 c1 c2 c3 c4 c5 c6
      exact ⟨a, ζ, fun _ _ => ⟨ha, hζ, fun M πr h s hA hm =>
        (hV₁ M πr h s hA hm).trans (hN M πr h s ⟨weightedDagDomain_sub _ hA.1, hA.2⟩)⟩⟩
    · exact ⟨0, 0, fun h0 h1 => absurd ⟨h0, h1⟩ hp⟩
  choose A Z hAZ using this
  exact ⟨A, Z, fun p h0 h1 => hAZ p h0 h1⟩

/-- **the count at equal masses from the triples**: on a model of 𝒟₂ whose masses all equal
`p ∈ (0, 1]`, the count is `1 + Σ (A p q)^(Z p) x` over the triples `(p, q, x)` of the state.

* `V`: the count (implicit)
* `A`, `Z`: the discount and the exponent at each mass (implicit)
* `hF`: the family of N2 counts at equal masses
* `p`: the mass (implicit)
* `hp0`: `0 < p`
* `hp1`: `p ≤ 1`
* `n`, `St`, `Ar`, `Ah`, `Γ`: the humans, states, actions and goal labels (implicit)
* `M`: the model (implicit)
* `πr`: the robot's policy (implicit)
* `hA`: `M` and `πr` are admissible in 𝒟₂
* `hm`: every mass is `p`
* `h`: the human
* `s`: the state

The result is that equation. -/
theorem CountN2Family.val_eq {V : RoundCountObject ℝ} {A Z : ℝ → ℝ} (hF : CountN2Family V A Z)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {n : ℕ} {St Ar Ah Γ : Type}
    {M : RoundModel n St Ar Ah Γ ℝ} {πr : St → FinDist ℝ Ar} (hA : Adm weightedDagDomain M πr)
    (hm : ∀ t, M.mass t = p) (h : Fin n) (s : St) :
    V.val M πr h s =
      1 + ((childTriples V M πr h s).map fun t => (A p * t.2.1) ^ Z p * t.2.2).sum := by
  obtain ⟨-, -, hN⟩ := hF p hp0 hp1
  rw [hN M πr h s hA hm, n2Count_eq_sum _ _ hA.1.1.1.form, childTriples, Multiset.map_map,
    Finset.sum_eq_multiset_sum]
  refine congrArg (1 + ·) (congrArg Multiset.sum (Multiset.map_congr rfl fun c _ => ?_))
  simp only [Function.comp_apply]
  rw [hN M πr h c hA hm]

/-! ### Two-level tree models with masses -/

section TwoW

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **the masses of a two-level tree**: `pr` at the root, `p i` at the child `i` and at the
leaves below it.

* `ι`, `κ`: the children of the root and the leaves below each child (implicit)
* `pr`: the mass of the root
* `p`: the mass of each child and of its leaves
* `v`: the state

The result is the mass of `v`. -/
def twoMass (pr : ℝ) (p : ι → ℝ) : Option (ι × Option κ) → ℝ
  | none => pr
  | some (i, _) => p i

/-- **a two-level tree model with masses lies in 𝒟₂**, under `unitPolicy`.

* `[Fintype ι]`, `[DecidableEq ι]`, `[Fintype κ]`, `[DecidableEq κ]`: `ι` is finite; equality in `ι`
  can be decided; `κ` is finite; equality in `κ` can be decided
* `ι`, `κ`: as in `twoMass` (implicit)
* `q`, `r`: the aim probabilities of the children and of the leaves (implicit)
* `pr`, `p`: the masses (implicit)
* `hq`: `0 ≤ q i ≤ 1`
* `hr`: `0 ≤ r i j ≤ 1`
* `hpr`: `0 < pr ≤ 1`
* `hp`: `0 < p i ≤ 1`

The result is the admissibility. -/
theorem twoW_adm {q : ι → ℝ} {r : ι → κ → ℝ} {pr : ℝ} {p : ι → ℝ}
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (hr : ∀ i j, 0 ≤ r i j ∧ r i j ≤ 1) (hpr : 0 < pr ∧ pr ≤ 1)
    (hp : ∀ i, 0 < p i ∧ p i ≤ 1) :
    Adm weightedDagDomain ((twoTree ι κ).weightedModel (twoLab ι κ q r) (twoMass pr p))
      unitPolicy :=
  FinTree.weightedModel_adm (twoLab_mem hq hr) fun
    | none => hpr
    | some (i, _) => hp i

/-- a leaf of a two-level tree model with masses has the count 1, under (CN0) on 𝒟₂.

* `[Fintype ι]`, `[DecidableEq ι]`, `[Fintype κ]`, `[DecidableEq κ]`: `ι` is finite; equality in `ι`
  can be decided; `κ` is finite; equality in `κ` can be decided
* `ι`, `κ`: as in `twoMass` (implicit)
* `V`: the count (implicit)
* `h0`: (CN0) on 𝒟₂
* `q`, `r`, `pr`, `p`: as in `twoW_adm` (implicit)
* `hA`: the model is admissible in 𝒟₂
* `i`, `j`: the leaf

The result is that the count at the leaf is 1. -/
theorem twoW_leaf {V : RoundCountObject ℝ} (h0 : AxiomCN0 V weightedDagDomain) {q : ι → ℝ}
    {r : ι → κ → ℝ} {pr : ℝ} {p : ι → ℝ}
    (hA : Adm weightedDagDomain ((twoTree ι κ).weightedModel (twoLab ι κ q r) (twoMass pr p))
      unitPolicy) (i : ι) (j : κ) :
    V.val ((twoTree ι κ).weightedModel (twoLab ι κ q r) (twoMass pr p)) unitPolicy 0
      (some (i, some j)) = 1 := by
  refine h0 _ _ _ _ hA fun c hc => ?_
  have := RoundModel.mem_children.2 hc
  rw [← Finset.mem_val, FinTree.weightedModel_children_val, twoTree_kids_leaf] at this
  exact Multiset.notMem_zero _ this

/-- the triples at a child of a two-level tree model with masses, whose leaves have siblings:
`(p i, r i j, 1)`.

* `[Fintype ι]`, `[DecidableEq ι]`, `[Fintype κ]`, `[DecidableEq κ]`: `ι` is finite; equality in `ι`
  can be decided; `κ` is finite; equality in `κ` can be decided
* `ι`, `κ`: as in `twoMass` (implicit)
* `[Nontrivial κ]`: every child has at least two leaves
* `V`: the count (implicit)
* `h0`: (CN0) on 𝒟₂
* `q`, `r`, `pr`, `p`: as in `twoW_adm` (implicit)
* `hA`: the model is admissible in 𝒟₂
* `i`: the child

The result is that equation of multisets. -/
theorem twoW_childTriples_child [Nontrivial κ] {V : RoundCountObject ℝ}
    (h0 : AxiomCN0 V weightedDagDomain) {q : ι → ℝ} {r : ι → κ → ℝ} {pr : ℝ} {p : ι → ℝ}
    (hA : Adm weightedDagDomain ((twoTree ι κ).weightedModel (twoLab ι κ q r) (twoMass pr p))
      unitPolicy) (i : ι) :
    childTriples V ((twoTree ι κ).weightedModel (twoLab ι κ q r) (twoMass pr p)) unitPolicy 0
      (some (i, none)) = (Finset.univ : Finset κ).val.map fun j => (p i, r i j, 1) := by
  rw [FinTree.weightedModel_childTriples, ← Multiset.map_coe, twoTree_kids_child,
    Multiset.map_map]
  refine Multiset.map_congr rfl fun j _ => ?_
  simp only [Function.comp_apply]
  rw [twoW_leaf h0 hA i j]
  exact Prod.ext rfl (Prod.ext (twoModel_aimProb_child (q := q) i j) rfl)

/-- the triples at the root of a two-level tree model with masses with at least two children:
`(p i, q i, V(child i))`.

* `[Fintype ι]`, `[DecidableEq ι]`, `[Fintype κ]`, `[DecidableEq κ]`: `ι` is finite; equality in `ι`
  can be decided; `κ` is finite; equality in `κ` can be decided
* `ι`, `κ`: as in `twoMass` (implicit)
* `[Nontrivial ι]`: the root has at least two children
* `V`: the count
* `q`, `r`, `pr`, `p`: as in `twoW_adm`

The result is that equation of multisets. -/
theorem twoW_childTriples_root [Nontrivial ι] (V : RoundCountObject ℝ) (q : ι → ℝ)
    (r : ι → κ → ℝ) (pr : ℝ) (p : ι → ℝ) :
    childTriples V ((twoTree ι κ).weightedModel (twoLab ι κ q r) (twoMass pr p)) unitPolicy 0
      none = (Finset.univ : Finset ι).val.map fun i => (p i, q i,
        V.val ((twoTree ι κ).weightedModel (twoLab ι κ q r) (twoMass pr p)) unitPolicy 0
          (some (i, none))) := by
  rw [FinTree.weightedModel_childTriples, ← Multiset.map_coe, twoTree_kids_root,
    Multiset.map_map]
  refine Multiset.map_congr rfl fun i _ => ?_
  simp only [Function.comp_apply]
  exact Prod.ext rfl (Prod.ext (twoModel_aimProb_root (r := r) i) rfl)

/-- **the term of a triple** `(p, q, x)` in the family: `(A p q)^(Z p) x`.

* `A`, `Z`: the discount and the exponent at each mass
* `t`: the triple

The result is a real. -/
noncomputable def termW (A Z : ℝ → ℝ) (t : ℝ × ℝ × ℝ) : ℝ := (A t.1 * t.2.1) ^ Z t.1 * t.2.2

/-- **a triple in range**: the mass in `(0, 1]`, the aim probability in `[0, 1]`, the count at
least 1.

* `t`: the triple

The result is a proposition. -/
def TripleIn (t : ℝ × ℝ × ℝ) : Prop := 0 < t.1 ∧ t.1 ≤ 1 ∧ 0 ≤ t.2.1 ∧ t.2.1 ≤ 1 ∧ 1 ≤ t.2.2

/-- **the count at a child of a two-level tree model with masses**: `1 + Σ_j (A p r_j)^(Z p)`,
under (CN0) on 𝒟₂ and (CW1); the triples at the child are those of the model with all masses
`p` (`twoW_childTriples_child`), where the count is N2.

* `[Fintype ι]`, `[DecidableEq ι]`, `[Fintype κ]`, `[DecidableEq κ]`: `ι` is finite; equality in `ι`
  can be decided; `κ` is finite; equality in `κ` can be decided
* `ι`, `κ`: as in `twoMass` (implicit)
* `[Nontrivial κ]`: every child has at least two leaves
* `V`: the count (implicit)
* `A`, `Z`: the discount and the exponent at each mass (implicit)
* `hF`: the family of N2 counts at equal masses
* `h0`: (CN0) on 𝒟₂
* `h1`: (CW1)
* `q`, `r`, `pr`, `p`: as in `twoW_adm` (implicit)
* `hq`, `hr`, `hpr`, `hp`: as in `twoW_adm`
* `i`: the child

The result is that equation. -/
theorem twoW_child_val [Nontrivial κ] {V : RoundCountObject ℝ} {A Z : ℝ → ℝ}
    (hF : CountN2Family V A Z) (h0 : AxiomCN0 V weightedDagDomain) (h1 : AxiomCW1 V)
    {q : ι → ℝ} {r : ι → κ → ℝ} {pr : ℝ} {p : ι → ℝ}
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (hr : ∀ i j, 0 ≤ r i j ∧ r i j ≤ 1)
    (hpr : 0 < pr ∧ pr ≤ 1) (hp : ∀ i, 0 < p i ∧ p i ≤ 1) (i : ι) :
    V.val ((twoTree ι κ).weightedModel (twoLab ι κ q r) (twoMass pr p)) unitPolicy 0
      (some (i, none)) = 1 + ∑ j, (A (p i) * r i j) ^ Z (p i) := by
  have hA := twoW_adm (κ := κ) hq hr hpr hp
  have hP := twoW_adm (κ := κ) (r := r) hq hr (hp i) fun _ => hp i
  have hm : ∀ u, ((twoTree ι κ).weightedModel (twoLab ι κ q r)
      (twoMass (p i) fun _ => p i)).mass u = p i := by
    intro u
    rw [FinTree.weightedModel_mass]
    rcases u with _ | ⟨_, _⟩ <;> rfl
  rw [h1 _ _ _ ⟨1, _, Unit, _, _, _, unitPolicy, 0, some (i, none), hA,
      twoW_childTriples_child h0 hA i, rfl⟩
    ⟨1, _, Unit, _, _, _, unitPolicy, 0, some (i, none), hP, twoW_childTriples_child h0 hP i, rfl⟩,
    hF.val_eq (hp i).1 (hp i).2 hP hm, twoW_childTriples_child h0 hP i, Multiset.map_map,
    Finset.sum_eq_multiset_sum]
  simp

/-- **The realisation in two-level tree models with masses** (the weighted analogue of
`countReal_gen`): under (CN0) on 𝒟₂ and (CW1), every family of at least two triples in range is
realised on 𝒟₂, at the root of a two-level tree model with the root mass `pr`; if every mass is
`pr` the count there is `1 + Σ termW`. Below the child `i` hang `K` leaves of mass `p i` with the
aim probability `((x i − 1)/K)^(1/Z)/A`, so that the child has the count `x i`
(`twoW_child_val`).

* `ι`: the children of the root (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`, `[Nontrivial ι]`: finitely many, at least two
* `V`: the count (implicit)
* `A`, `Z`: the discount and the exponent at each mass (implicit)
* `hF`: the family of N2 counts at equal masses
* `h0`: (CN0) on 𝒟₂
* `h1`: (CW1)
* `t`: the triples
* `ht`: every triple is in range
* `pr`: the mass of the root (implicit)
* `hpr`: `0 < pr ≤ 1`

The result is the realised count, with its value when every mass is `pr`. -/
theorem twoW_real [Nontrivial ι] {V : RoundCountObject ℝ} {A Z : ℝ → ℝ}
    (hF : CountN2Family V A Z) (h0 : AxiomCN0 V weightedDagDomain) (h1 : AxiomCW1 V)
    (t : ι → ℝ × ℝ × ℝ) (ht : ∀ i, TripleIn (t i)) {pr : ℝ} (hpr : 0 < pr ∧ pr ≤ 1) :
    ∃ v, CountRecW V weightedDagDomain ((Finset.univ : Finset ι).val.map t) v ∧
      ((∀ i, (t i).1 = pr) → v = 1 + ∑ i, termW A Z (t i)) := by
  have hpos : ∀ i, 0 < A (t i).1 ^ Z (t i).1 :=
    fun i => Real.rpow_pos_of_pos (hF _ (ht i).1 (ht i).2.1).1 _
  obtain ⟨K, hK⟩ := exists_nat_ge (∑ i, ((t i).2.2 - 1) / A (t i).1 ^ Z (t i).1)
  have hKpos : (0 : ℝ) < ((K + 2 : ℕ) : ℝ) := by positivity
  -- the aim probability of the leaves below each child
  have hu : ∀ i, 0 ≤ ((t i).2.2 - 1) / ((K + 2 : ℕ) : ℝ) ∧
      ((t i).2.2 - 1) / ((K + 2 : ℕ) : ℝ) ≤ A (t i).1 ^ Z (t i).1 := by
    intro i
    refine ⟨div_nonneg (by linarith [(ht i).2.2.2.2]) hKpos.le, ?_⟩
    have e : ((t i).2.2 - 1) / A (t i).1 ^ Z (t i).1 ≤ ((K + 2 : ℕ) : ℝ) := by
      calc _ ≤ ∑ i, ((t i).2.2 - 1) / A (t i).1 ^ Z (t i).1 :=
            Finset.single_le_sum (f := fun j => ((t j).2.2 - 1) / A (t j).1 ^ Z (t j).1)
              (fun j _ => div_nonneg (by linarith [(ht j).2.2.2.2]) (hpos j).le)
              (Finset.mem_univ i)
        _ ≤ K := hK
        _ ≤ ((K + 2 : ℕ) : ℝ) := by push_cast; linarith
    rw [div_le_iff₀ (hpos i)] at e
    rw [div_le_iff₀ hKpos]
    linarith
  set ρ : ι → ℝ := fun i =>
    (((t i).2.2 - 1) / ((K + 2 : ℕ) : ℝ)) ^ (Z (t i).1)⁻¹ / A (t i).1 with hρ
  have hρe : ∀ i, (A (t i).1 * ρ i) ^ Z (t i).1 = ((t i).2.2 - 1) / ((K + 2 : ℕ) : ℝ) := by
    intro i
    have ha := hF _ (ht i).1 (ht i).2.1
    rw [hρ, mul_div_cancel₀ _ ha.1.ne', Real.rpow_inv_rpow (hu i).1 ha.2.1.ne']
  have hρ01 : ∀ i, 0 ≤ ρ i ∧ ρ i ≤ 1 := by
    intro i
    have ha := hF _ (ht i).1 (ht i).2.1
    refine ⟨div_nonneg (Real.rpow_nonneg (hu i).1 _) ha.1.le, ?_⟩
    rw [hρ, div_le_one ha.1]
    calc _ ≤ (A (t i).1 ^ Z (t i).1) ^ (Z (t i).1)⁻¹ :=
          Real.rpow_le_rpow (hu i).1 (hu i).2 (inv_nonneg.2 ha.2.1.le)
      _ = A (t i).1 := Real.rpow_rpow_inv ha.1.le ha.2.1.ne'
  -- the model
  have hq : ∀ i, 0 ≤ (t i).2.1 ∧ (t i).2.1 ≤ 1 := fun i => ⟨(ht i).2.2.1, (ht i).2.2.2.1⟩
  have hr : ∀ (i : ι) (_ : Fin (K + 2)), 0 ≤ ρ i ∧ ρ i ≤ 1 := fun i _ => hρ01 i
  have hp : ∀ i, 0 < (t i).1 ∧ (t i).1 ≤ 1 := fun i => ⟨(ht i).1, (ht i).2.1⟩
  have hA := twoW_adm (κ := Fin (K + 2)) hq hr hpr hp
  have hc : ∀ i, V.val ((twoTree ι (Fin (K + 2))).weightedModel
      (twoLab ι (Fin (K + 2)) (fun i => (t i).2.1) fun i _ => ρ i)
      (twoMass pr fun i => (t i).1)) unitPolicy 0 (some (i, none)) = (t i).2.2 := by
    intro i
    rw [twoW_child_val hF h0 h1 hq hr hpr hp i]
    simp only [hρe, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  have hroot : childTriples V ((twoTree ι (Fin (K + 2))).weightedModel
      (twoLab ι (Fin (K + 2)) (fun i => (t i).2.1) fun i _ => ρ i)
      (twoMass pr fun i => (t i).1)) unitPolicy 0 none = (Finset.univ : Finset ι).val.map t := by
    rw [twoW_childTriples_root]
    exact Multiset.map_congr rfl fun i _ => by rw [hc i]
  refine ⟨_, ⟨1, _, Unit, _, _, _, unitPolicy, 0, none, hA, hroot, rfl⟩, fun hall => ?_⟩
  have hm : ∀ u, ((twoTree ι (Fin (K + 2))).weightedModel
      (twoLab ι (Fin (K + 2)) (fun i => (t i).2.1) fun i _ => ρ i)
      (twoMass pr fun i => (t i).1)).mass u = pr := by
    intro u
    rw [FinTree.weightedModel_mass]
    rcases u with _ | ⟨i, _⟩
    · rfl
    · exact hall i
  rw [hF.val_eq hpr.1 hpr.2 hA hm, hroot, Multiset.map_map, Finset.sum_eq_multiset_sum]
  refine congrArg (1 + ·) (congrArg Multiset.sum (Multiset.map_congr rfl fun i _ => ?_))
  simp only [Function.comp_apply, termW, hall i]

end TwoW

/-! ### The local rule on 𝒟₂ -/

section Local

variable {V : RoundCountObject ℝ} {A Z : ℝ → ℝ}

/-- **every multiset of at least two triples in range is realised on 𝒟₂** (`twoW_real` on the
list of the multiset).

* `V`: the count (implicit)
* `A`, `Z`: the discount and the exponent at each mass (implicit)
* `hF`: the family of N2 counts at equal masses
* `h0`: (CN0) on 𝒟₂
* `h1`: (CW1)
* `m`: the multiset (implicit)
* `hm`: every triple of `m` is in range
* `hc`: `m` has at least two triples

The result is that some count realises `m`. -/
theorem countRecW_real (hF : CountN2Family V A Z) (h0 : AxiomCN0 V weightedDagDomain)
    (h1 : AxiomCW1 V) {m : Multiset (ℝ × ℝ × ℝ)} (hm : ∀ t ∈ m, TripleIn t)
    (hc : 2 ≤ Multiset.card m) : ∃ v, CountRecW V weightedDagDomain m v := by
  have hl : 2 ≤ m.toList.length := by rwa [Multiset.length_toList]
  have : Nontrivial (Fin m.toList.length) := Fin.nontrivial_iff_two_le.2 hl
  obtain ⟨v, hv, -⟩ := twoW_real hF h0 h1 (fun i => m.toList.get i)
    (fun i => hm _ (Multiset.mem_toList.1 (List.get_mem _ i))) (pr := 1) ⟨one_pos, le_rfl⟩
  rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList] at hv
  exact ⟨v, hv⟩

/-- **a triple beside a successor of the same mass that is never reached**: the count of
`{t, (p, 0, 1)}`, `p` the mass of `t`, is `1 + termW t`; the two-level tree model with all masses
`p` realises it, and there the count is N2 with `A p`, `Z p` (`twoW_real`).

* `V`: the count (implicit)
* `A`, `Z`: the discount and the exponent at each mass (implicit)
* `hF`: the family of N2 counts at equal masses
* `h0`: (CN0) on 𝒟₂
* `h1`: (CW1)
* `t`: the triple (implicit)
* `ht`: `t` is in range

The result is the realised count. -/
theorem countRecW_pure (hF : CountN2Family V A Z) (h0 : AxiomCN0 V weightedDagDomain)
    (h1 : AxiomCW1 V) {t : ℝ × ℝ × ℝ} (ht : TripleIn t) :
    CountRecW V weightedDagDomain (t ::ₘ (t.1, 0, 1) ::ₘ 0) (1 + termW A Z t) := by
  have hd : TripleIn (t.1, 0, 1) := ⟨ht.1, ht.2.1, le_rfl, zero_le_one, le_rfl⟩
  obtain ⟨v, hv, hval⟩ := twoW_real hF h0 h1 ![t, (t.1, 0, 1)]
    (fun i => by fin_cases i <;> assumption) (pr := t.1) ⟨ht.1, ht.2.1⟩
  have e : (Finset.univ : Finset (Fin 2)).val.map ![t, (t.1, 0, 1)] = t ::ₘ (t.1, 0, 1) ::ₘ 0 :=
    rfl
  have hz : termW A Z (t.1, 0, 1) = 0 := by
    simp [termW, Real.zero_rpow (hF _ ht.1 ht.2.1).2.1.ne']
  rw [e, hval fun i => by fin_cases i <;> rfl] at hv
  simpa [Fin.sum_univ_two, hz] using hv

/-- a triple in range keeps its mass in range with the aim probability 0 and the count 1.

* `t`: the triple (implicit)
* `ht`: `t` is in range

The result is `TripleIn (t.1, 0, 1)`. -/
theorem TripleIn.dummy {t : ℝ × ℝ × ℝ} (ht : TripleIn t) : TripleIn (t.1, 0, 1) :=
  ⟨ht.1, ht.2.1, le_rfl, zero_le_one, le_rfl⟩

/-- **The decomposition** (the weighted analogue of `countR_decomp`): under (CN0) on 𝒟₂, (CW1) to
(CW3), the count of `{(p, 0, 1), t} + l`, `p` the mass of `t`, is `1 + termW t + Σ_l termW`. By
induction on `l`: (CW2) adds the pair `{t, (p, 0, 1)}` (`countRecW_pure`) to the multiset of the
next triple, and (CW3) removes the triple `(p′, 0, 1)` of that one; every multiset used is
realised (`countRecW_real`).

* `V`: the count (implicit)
* `A`, `Z`: the discount and the exponent at each mass (implicit)
* `hF`: the family of N2 counts at equal masses
* `h0`: (CN0) on 𝒟₂
* `h1`, `h2`, `h3`: (CW1), (CW2), (CW3)
* `l`: the other triples
* `t`: the triple
* `ht`: `t` is in range
* `hl`: the triples of `l` are in range

The result is the realised count. -/
theorem countRecW_decomp (hF : CountN2Family V A Z) (h0 : AxiomCN0 V weightedDagDomain)
    (h1 : AxiomCW1 V) (h2 : AxiomCW2 V) (h3 : AxiomCW3 V) (l : List (ℝ × ℝ × ℝ))
    (t : ℝ × ℝ × ℝ) (ht : TripleIn t) (hl : ∀ s ∈ l, TripleIn s) :
    CountRecW V weightedDagDomain ((t.1, 0, 1) ::ₘ t ::ₘ (l : Multiset (ℝ × ℝ × ℝ)))
      (1 + termW A Z t + (l.map (termW A Z)).sum) := by
  induction l generalizing t with
  | nil =>
    have := countRecW_pure hF h0 h1 ht
    rw [Multiset.cons_swap] at this
    simpa using this
  | cons s l ih =>
    have hs := hl s List.mem_cons_self
    have hl' : ∀ u ∈ l, TripleIn u := fun u hu => hl u (List.mem_cons_of_mem _ hu)
    have hin : ∀ u ∈ (t.1, (0 : ℝ), (1 : ℝ)) ::ₘ t ::ₘ (s.1, 0, 1) ::ₘ s ::ₘ
        (l : Multiset (ℝ × ℝ × ℝ)), TripleIn u := by
      intro u hu
      simp only [Multiset.mem_cons, Multiset.mem_coe] at hu
      rcases hu with rfl | rfl | rfl | rfl | hu
      exacts [ht.dummy, ht, hs.dummy, hs, hl' u hu]
    obtain ⟨v, hv⟩ := countRecW_real hF h0 h1 hin (by simp)
    obtain ⟨v', hv'⟩ := countRecW_real hF h0 h1
      (m := (t.1, (0 : ℝ), (1 : ℝ)) ::ₘ t ::ₘ s ::ₘ (l : Multiset (ℝ × ℝ × ℝ))) (fun u hu => by
        simp only [Multiset.mem_cons, Multiset.mem_coe] at hu
        rcases hu with rfl | rfl | rfl | hu
        exacts [ht.dummy, ht, hs, hl' u hu]) (by simp)
    have e : (t.1, (0 : ℝ), (1 : ℝ)) ::ₘ t ::ₘ (s.1, 0, 1) ::ₘ s ::ₘ
        (l : Multiset (ℝ × ℝ × ℝ)) = (t ::ₘ (t.1, 0, 1) ::ₘ 0) + ((s.1, 0, 1) ::ₘ s ::ₘ ↑l) := by
      simp only [Multiset.cons_add, Multiset.zero_add, Multiset.cons_swap]
    have hsum := h2 _ _ _ _ _ (countRecW_pure hF h0 h1 ht) (ih s hs hl') (e ▸ hv)
    have e' : (t.1, (0 : ℝ), (1 : ℝ)) ::ₘ t ::ₘ (s.1, 0, 1) ::ₘ s ::ₘ
        (l : Multiset (ℝ × ℝ × ℝ)) = (s.1, 0, 1) ::ₘ ((t.1, 0, 1) ::ₘ t ::ₘ s ::ₘ ↑l) := by
      rw [Multiset.cons_swap t, Multiset.cons_swap (t.1, (0 : ℝ), (1 : ℝ))]
    have hvv := h3 _ s.1 1 v v' (by rw [← e']; exact hv) hv'
    rw [← Multiset.cons_coe, List.map_cons, List.sum_cons]
    convert hv' using 1
    linarith

/-- **the realised count of a list of at least two triples in range** is `1 + Σ termW`
(`countRecW_decomp`, then (CW3) removes the triple `(p, 0, 1)`).

* `V`: the count (implicit)
* `A`, `Z`: the discount and the exponent at each mass (implicit)
* `hF`: the family of N2 counts at equal masses
* `h0`: (CN0) on 𝒟₂
* `h1`, `h2`, `h3`: (CW1), (CW2), (CW3)
* `l`: the triples (implicit)
* `hl`: the triples of `l` are in range
* `h2l`: `l` has at least two triples

The result is the realised count. -/
theorem countRecW_eval (hF : CountN2Family V A Z) (h0 : AxiomCN0 V weightedDagDomain)
    (h1 : AxiomCW1 V) (h2 : AxiomCW2 V) (h3 : AxiomCW3 V) {l : List (ℝ × ℝ × ℝ)}
    (hl : ∀ t ∈ l, TripleIn t) (h2l : 2 ≤ l.length) :
    CountRecW V weightedDagDomain (l : Multiset (ℝ × ℝ × ℝ)) (1 + (l.map (termW A Z)).sum) := by
  obtain _ | ⟨t, l⟩ := l
  · simp at h2l
  obtain ⟨v, hv⟩ := countRecW_real hF h0 h1 (m := ((t :: l : List _) : Multiset _))
    (fun u hu => hl u (Multiset.mem_coe.1 hu)) (by simpa using h2l)
  have e := countRecW_decomp hF h0 h1 h2 h3 l t (hl t List.mem_cons_self)
    fun u hu => hl u (List.mem_cons_of_mem _ hu)
  rw [Multiset.cons_coe] at e
  rw [← h3 _ t.1 1 _ _ e hv] at hv
  rwa [List.map_cons, List.sum_cons, ← add_assoc]

/-- **The local rule on 𝒟₂**: under the family of N2 counts at equal masses, (CN0) on 𝒟₂ and
(CW1) to (CW3), at a state whose successors have counts at least 1 the count is
`1 + Σ_c termW(Ψ(c), q_c, V(c))`; the triples of the state are realised with the triple
`(p, 0, 1)` beside them (`countRecW_decomp`), and (CW3) removes it.

* `V`: the count (implicit)
* `A`, `Z`: the discount and the exponent at each mass (implicit)
* `hF`: the family of N2 counts at equal masses
* `h0`: (CN0) on 𝒟₂
* `h1`, `h2`, `h3`: (CW1), (CW2), (CW3)
* `n`, `St`, `Ar`, `Ah`, `Γ`: the humans, states, actions and goal labels (implicit)
* `M`: the model (implicit)
* `πr`: the robot's policy (implicit)
* `hA`: `M` and `πr` are admissible in 𝒟₂
* `h`: the human
* `s`: the state
* `hge`: the successors of `s` have counts at least 1

The result is that equation. -/
theorem localRuleW_of (hF : CountN2Family V A Z) (h0 : AxiomCN0 V weightedDagDomain)
    (h1 : AxiomCW1 V) (h2 : AxiomCW2 V) (h3 : AxiomCW3 V) {n : ℕ} {St Ar Ah Γ : Type}
    {M : RoundModel n St Ar Ah Γ ℝ} {πr : St → FinDist ℝ Ar} (hA : Adm weightedDagDomain M πr)
    (h : Fin n) (s : St) (hge : ∀ c ∈ M.children s, 1 ≤ V.val M πr h c) :
    V.val M πr h s = 1 + ∑ c ∈ M.children s,
      termW A Z (M.mass c, M.aimProb πr h s c, V.val M πr h c) := by
  have hM : M.WF := hA.1.1.1
  have hsum : ∑ c ∈ M.children s, termW A Z (M.mass c, M.aimProb πr h s c, V.val M πr h c) =
      ((childTriples V M πr h s).map (termW A Z)).sum := by
    rw [childTriples, Multiset.map_map, Finset.sum_eq_multiset_sum]
    rfl
  rw [hsum]
  by_cases hz : childTriples V M πr h s = 0
  · rw [hz, Multiset.map_zero, Multiset.sum_zero, add_zero]
    refine h0 M πr h s hA fun c hc => ?_
    have : (M.mass c, M.aimProb πr h s c, V.val M πr h c) ∈ childTriples V M πr h s :=
      Multiset.mem_map.2 ⟨c, RoundModel.mem_children.2 hc, rfl⟩
    rw [hz] at this
    exact Multiset.notMem_zero _ this
  obtain ⟨t, l, hl⟩ : ∃ t l, (childTriples V M πr h s).toList = t :: l :=
    List.exists_cons_of_ne_nil (by simpa using hz)
  have hm : childTriples V M πr h s = t ::ₘ (l : Multiset (ℝ × ℝ × ℝ)) := by
    rw [Multiset.cons_coe, ← hl, Multiset.coe_toList]
  have hin : ∀ u ∈ childTriples V M πr h s, TripleIn u := by
    intro u hu
    obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hu
    have hcc := RoundModel.mem_children.1 hc
    exact ⟨(hA.1.2 c).1, (hA.1.2 c).2, RoundModel.aimProb_nonneg hM hA.2 hcc,
      RoundModel.aimProb_le_one hM hA.2 hcc.1, hge c hc⟩
  have e := countRecW_decomp hF h0 h1 h2 h3 l t
    (hin t (by rw [hm]; exact Multiset.mem_cons_self _ _)) fun u hu =>
      hin u (by rw [hm]; exact Multiset.mem_cons_of_mem (Multiset.mem_coe.2 hu))
  rw [← hm] at e
  rw [← h3 _ t.1 1 _ _ e ⟨n, St, Ar, Ah, Γ, M, πr, h, s, hA, rfl, rfl⟩, hm, Multiset.map_cons,
    Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe, add_assoc]

/-- **the count is at least 1 on 𝒟₂**, by induction on the rank with the local rule
(`localRuleW_of`), whose terms are not negative.

* `V`: the count (implicit)
* `A`, `Z`: the discount and the exponent at each mass (implicit)
* `hF`: the family of N2 counts at equal masses
* `h0`: (CN0) on 𝒟₂
* `h1`, `h2`, `h3`: (CW1), (CW2), (CW3)
* `n`, `St`, `Ar`, `Ah`, `Γ`: the humans, states, actions and goal labels (implicit)
* `M`: the model (implicit)
* `πr`: the robot's policy (implicit)
* `hA`: `M` and `πr` are admissible in 𝒟₂
* `h`: the human
* `s`: the state

The result is `1 ≤ V.val M πr h s`. -/
theorem one_le_of_localRuleW (hF : CountN2Family V A Z) (h0 : AxiomCN0 V weightedDagDomain)
    (h1 : AxiomCW1 V) (h2 : AxiomCW2 V) (h3 : AxiomCW3 V) {n : ℕ} {St Ar Ah Γ : Type}
    {M : RoundModel n St Ar Ah Γ ℝ} {πr : St → FinDist ℝ Ar} (hA : Adm weightedDagDomain M πr)
    (h : Fin n) (s : St) : 1 ≤ V.val M πr h s := by
  have hM : M.WF := hA.1.1.1
  suffices ∀ k s, M.rank s < k → 1 ≤ V.val M πr h s from this _ s (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => intro s hs; omega
  | succ k ih =>
    intro s hs
    have hch : ∀ c ∈ M.children s, 1 ≤ V.val M πr h c := fun c hc => ih c (by
      have := RoundModel.rank_lt_of_isChild hM.form (RoundModel.mem_children.1 hc)
      omega)
    rw [localRuleW_of hF h0 h1 h2 h3 hA h s hch]
    have : 0 ≤ ∑ c ∈ M.children s, termW A Z (M.mass c, M.aimProb πr h s c, V.val M πr h c) :=
      Finset.sum_nonneg fun c hc => mul_nonneg (Real.rpow_nonneg (mul_nonneg
        (hF _ (hA.1.2 c).1 (hA.1.2 c).2).1.le
        (RoundModel.aimProb_nonneg hM hA.2 (RoundModel.mem_children.1 hc))) _)
        (by linarith [hch c hc])
    linarith

end Local

/-! ### The split fixes the exponent -/

section Split

variable {V : RoundCountObject ℝ} {A Z : ℝ → ℝ}

/-- **the split on the terms**: with the local rule, the split axiom of G2 at the triples
`{(p₁ + p₂, q, 1), (1, 0, 1)}` and `{(p₁, q p₁/(p₁ + p₂), 1), (p₂, q p₂/(p₁ + p₂), 1), (1, 0, 1)}`
(`countRecW_eval`) gives `(A(p) q)^Z(p) = Σ_i (A(p_i) q p_i/p)^Z(p_i)` with `p = p₁ + p₂`.

* `V`: the count (implicit)
* `A`, `Z`: the discount and the exponent at each mass (implicit)
* `hF`: the family of N2 counts at equal masses
* `h0`: (CN0) on 𝒟₂
* `h1`, `h2`, `h3`: (CW1), (CW2), (CW3)
* `hS`: the split axiom of G2
* `p₁`, `p₂`, `q`: the masses and the aim probability (implicit)
* `hp₁`, `hp₂`: `0 < p₁`, `0 < p₂`
* `hp`: `p₁ + p₂ ≤ 1`
* `hq0`, `hq1`: `0 < q ≤ 1`

The result is that equation. -/
theorem termW_split (hF : CountN2Family V A Z) (h0 : AxiomCN0 V weightedDagDomain)
    (h1 : AxiomCW1 V) (h2 : AxiomCW2 V) (h3 : AxiomCW3 V) (hS : AxiomG2Split V)
    {p₁ p₂ q : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp : p₁ + p₂ ≤ 1) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    (A (p₁ + p₂) * q) ^ Z (p₁ + p₂) = (A p₁ * (q * p₁ / (p₁ + p₂))) ^ Z p₁ +
      (A p₂ * (q * p₂ / (p₁ + p₂))) ^ Z p₂ := by
  have hP : 0 < p₁ + p₂ := by linarith
  have hd : TripleIn (1, 0, 1) := ⟨one_pos, le_rfl, le_rfl, zero_le_one, le_rfl⟩
  have hr : ∀ p', 0 < p' → p' ≤ p₁ + p₂ → TripleIn (p', q * p' / (p₁ + p₂), 1) := fun p' h h' =>
    ⟨h, by linarith, by positivity, by rw [div_le_one hP]; nlinarith, le_rfl⟩
  have e := countRecW_eval hF h0 h1 h2 h3 (l := [(p₁ + p₂, q, 1), (1, 0, 1)]) (fun u hu => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    exacts [⟨hP, hp, hq0.le, hq1, le_rfl⟩, hd]) (by simp)
  have e' := countRecW_eval hF h0 h1 h2 h3
    (l := [(p₁, q * p₁ / (p₁ + p₂), 1), (p₂, q * p₂ / (p₁ + p₂), 1), (1, 0, 1)]) (fun u hu => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl
      exacts [hr p₁ hp₁ (by linarith), hr p₂ hp₂ (by linarith), hd]) (by simp)
  have := hS ((1, 0, 1) ::ₘ 0) p₁ p₂ q 1 _ _ hp₁ hp₂ hp hq0 hq1 e e'
  have hz : termW A Z (1, 0, 1) = 0 := by
    simp [termW, Real.zero_rpow (hF 1 one_pos le_rfl).2.1.ne']
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hz] at this
  simp only [termW, mul_one] at this
  linarith

/-- **three points fix two powers**: `A₀ X₀^k = B X₁^k + C X₂^k` for `k = 0, 1, 2` with
`B, C > 0` gives `X₁ = X₀` and `X₂ = X₀`, since `B (X₀ − X₁)² + C (X₀ − X₂)² = 0`.

* `A₀`, `B`, `C`, `X₀`, `X₁`, `X₂`: the reals (implicit)
* `hB`, `hC`: `0 < B`, `0 < C`
* `e0`, `e1`, `e2`: the equations at `k = 0, 1, 2`

The result is `X₁ = X₀ ∧ X₂ = X₀`. -/
theorem three_point_eq {A₀ B C X₀ X₁ X₂ : ℝ} (hB : 0 < B) (hC : 0 < C) (e0 : A₀ = B + C)
    (e1 : A₀ * X₀ = B * X₁ + C * X₂) (e2 : A₀ * X₀ ^ 2 = B * X₁ ^ 2 + C * X₂ ^ 2) :
    X₁ = X₀ ∧ X₂ = X₀ := by
  have h : B * (X₀ - X₁) ^ 2 + C * (X₀ - X₂) ^ 2 = 0 := by
    linear_combination (-X₀ ^ 2) * e0 + 2 * X₀ * e1 - e2
  have h₁ := mul_nonneg hB.le (sq_nonneg (X₀ - X₁))
  have h₂ := mul_nonneg hC.le (sq_nonneg (X₀ - X₂))
  have k₁ : (X₀ - X₁) ^ 2 = 0 := (mul_eq_zero.1 (by linarith : B * (X₀ - X₁) ^ 2 = 0)).resolve_left
    hB.ne'
  have k₂ : (X₀ - X₂) ^ 2 = 0 := (mul_eq_zero.1 (by linarith : C * (X₀ - X₂) ^ 2 = 0)).resolve_left
    hC.ne'
  exact ⟨by linarith [pow_eq_zero_iff (n := 2) two_ne_zero |>.1 k₁],
    by linarith [pow_eq_zero_iff (n := 2) two_ne_zero |>.1 k₂]⟩

/-- **the split fixes the exponent**: `Z(p₁) = Z(p₁ + p₂)` and `Z(p₂) = Z(p₁ + p₂)`; the split
on the terms (`termW_split`) at `q = 1, ½, ¼` is `A₀ X₀^k = B X₁^k + C X₂^k` with `X = (½)^Z`
(`three_point_eq`).

* `V`: the count (implicit)
* `A`, `Z`: the discount and the exponent at each mass (implicit)
* `hF`: the family of N2 counts at equal masses
* `h0`: (CN0) on 𝒟₂
* `h1`, `h2`, `h3`: (CW1), (CW2), (CW3)
* `hS`: the split axiom of G2
* `p₁`, `p₂`: the masses (implicit)
* `hp₁`, `hp₂`: `0 < p₁`, `0 < p₂`
* `hp`: `p₁ + p₂ ≤ 1`

The result is `Z p₁ = Z (p₁ + p₂) ∧ Z p₂ = Z (p₁ + p₂)`. -/
theorem exponentW_split (hF : CountN2Family V A Z) (h0 : AxiomCN0 V weightedDagDomain)
    (h1 : AxiomCW1 V) (h2 : AxiomCW2 V) (h3 : AxiomCW3 V) (hS : AxiomG2Split V)
    {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hp : p₁ + p₂ ≤ 1) :
    Z p₁ = Z (p₁ + p₂) ∧ Z p₂ = Z (p₁ + p₂) := by
  have hP : 0 < p₁ + p₂ := by linarith
  have ha := (hF _ hP hp).1
  have ha₁ := (hF p₁ hp₁ (by linarith)).1
  have ha₂ := (hF p₂ hp₂ (by linarith)).1
  have key : ∀ q, 0 < q → q ≤ 1 → A (p₁ + p₂) ^ Z (p₁ + p₂) * q ^ Z (p₁ + p₂) =
      (A p₁ * (p₁ / (p₁ + p₂))) ^ Z p₁ * q ^ Z p₁ +
        (A p₂ * (p₂ / (p₁ + p₂))) ^ Z p₂ * q ^ Z p₂ := by
    intro q hq0 hq1
    have := termW_split hF h0 h1 h2 h3 hS hp₁ hp₂ hp hq0 hq1
    rw [Real.mul_rpow ha.le hq0.le,
      show A p₁ * (q * p₁ / (p₁ + p₂)) = A p₁ * (p₁ / (p₁ + p₂)) * q by ring,
      show A p₂ * (q * p₂ / (p₁ + p₂)) = A p₂ * (p₂ / (p₁ + p₂)) * q by ring,
      Real.mul_rpow (by positivity) hq0.le, Real.mul_rpow (by positivity) hq0.le] at this
    exact this
  have k1 := key 1 one_pos le_rfl
  have k2 := key (1 / 2) (by norm_num) (by norm_num)
  have k4 := key (1 / 4) (by norm_num) (by norm_num)
  simp only [Real.one_rpow, mul_one] at k1
  have q4 : ∀ z : ℝ, ((1 : ℝ) / 4) ^ z = (((1 : ℝ) / 2) ^ z) ^ 2 := fun z => by
    rw [sq, ← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  rw [q4, q4, q4] at k4
  obtain ⟨e1, e2⟩ := three_point_eq (by positivity) (by positivity) k1 k2 k4
  exact ⟨half_rpow_injective e1, half_rpow_injective e2⟩

/-- **the exponent does not depend on the mass**: `Z p = Z p′` for `p, p′ ∈ (0, 1]`, through
`p/2 + p′/2` (`exponentW_split`).

* `V`: the count (implicit)
* `A`, `Z`: the discount and the exponent at each mass (implicit)
* `hF`: the family of N2 counts at equal masses
* `h0`: (CN0) on 𝒟₂
* `h1`, `h2`, `h3`: (CW1), (CW2), (CW3)
* `hS`: the split axiom of G2
* `p`, `p'`: the masses (implicit)
* `hp0`, `hp1`: `0 < p ≤ 1`
* `hp'0`, `hp'1`: `0 < p′ ≤ 1`

The result is `Z p = Z p'`. -/
theorem exponentW_const (hF : CountN2Family V A Z) (h0 : AxiomCN0 V weightedDagDomain)
    (h1 : AxiomCW1 V) (h2 : AxiomCW2 V) (h3 : AxiomCW3 V) (hS : AxiomG2Split V)
    {p p' : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hp'0 : 0 < p') (hp'1 : p' ≤ 1) : Z p = Z p' := by
  have a := (exponentW_split hF h0 h1 h2 h3 hS (p₁ := p / 2) (p₂ := p / 2) (by positivity)
    (by positivity) (by linarith)).1
  have b := (exponentW_split hF h0 h1 h2 h3 hS (p₁ := p' / 2) (p₂ := p' / 2) (by positivity)
    (by positivity) (by linarith)).1
  have c := exponentW_split hF h0 h1 h2 h3 hS (p₁ := p / 2) (p₂ := p' / 2) (by positivity)
    (by positivity) (by linarith)
  rw [add_halves] at a b
  linarith [c.1, c.2]

end Split

/-! ### The theorem -/

/-- **G2 from the compatibility at every mass, sharpened**: the compatibility at every mass, the
split axiom, (CN0) on 𝒟₂ and (CW1) to (CW3) give N2-w on 𝒟₂ for some `a, ζ > 0`, with the
precision `p₀ ∈ (0, 1]`. The family of N2 counts at equal masses (`countN2Family_of_compatAll`)
gives the local rule on 𝒟₂ (`localRuleW_of`, `one_le_of_localRuleW`), and the split makes the
exponent the same at every mass (`exponentW_const`). So the count has the shape of G2 with
`W(p) = A(p)^ζ` and `a = 1`, and `firstTheoremCountWeighted` concludes.

* `V`: the count (implicit)
* `p₀`: the precision (implicit)
* `h0'`, `h1'`: `0 < p₀ ≤ 1`
* `hC`: the compatibility at every mass
* `hS`: the split axiom of G2
* `c0`: (CN0) on 𝒟₂
* `c1`, `c2`, `c3`: (CW1), (CW2), (CW3)

The result is N2-w on 𝒟₂ for some `a, ζ > 0`. -/
theorem countWeighted_of_compatAll {V : RoundCountObject ℝ} {p₀ : ℝ} (h0' : 0 < p₀)
    (h1' : p₀ ≤ 1) (hC : AxiomG2CompatAll V) (hS : AxiomG2Split V)
    (c0 : AxiomCN0 V weightedDagDomain) (c1 : AxiomCW1 V) (c2 : AxiomCW2 V) (c3 : AxiomCW3 V) :
    ∃ a ζ : ℝ, 0 < a ∧ 0 < ζ ∧
      ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar)
        (h : Fin n) (s : St), Adm weightedDagDomain M πr →
        V.val M πr h s = (n2WeightCount a ζ p₀).val M πr h s := by
  obtain ⟨A, Z, hF⟩ := countN2Family_of_compatAll hC
  refine firstTheoremCountWeighted V p₀ h0' h1' (hC p₀ h0' h1') ⟨fun p => A p ^ Z p₀, 1, Z p₀,
    one_pos, fun p hp hp1 => Real.rpow_nonneg (hF p hp hp1).1.le _, ?_⟩ hS
  intro n St Ar Ah Γ M πr h s hA
  rw [localRuleW_of hF c0 c1 c2 c3 hA h s fun c _ => one_le_of_localRuleW hF c0 c1 c2 c3 hA h c]
  refine congrArg (1 + ·) (Finset.sum_congr rfl fun c hc => ?_)
  have hm := hA.1.2 c
  have hq0 := RoundModel.aimProb_nonneg hA.1.1.1 hA.2 (h := h) (RoundModel.mem_children.1 hc)
  simp only [termW]
  rw [exponentW_const hF c0 c1 c2 c3 hS hm.1 hm.2 h0' h1', one_mul,
    Real.mul_rpow (hF _ hm.1 hm.2).1.le hq0]

/-- **`FirstTheoremCountWeightedAll` holds** (`countWeighted_of_compatAll`; (CW4) and (CW6) are
not used).

The result is `FirstTheoremCountWeightedAll`. -/
theorem firstTheoremCountWeightedAll : FirstTheoremCountWeightedAll :=
  fun _ _ h0' h1' hC hS c0 c1 c2 c3 _ _ => countWeighted_of_compatAll h0' h1' hC hS c0 c1 c2 c3

end SafeAgents

import SafeAgents.Power.Axioms.CountTreeIndep
import SafeAgents.Models.Domains.Operations

/-!
# Trial: the bridge G0 on the domain of trees with singleton goals (step (g) of plan task 3.8)

The claims of `notes/phase-a-g-semimarkov.md`, Sections 4.3 to 4.6, on `singletonTreeDomain`
(`SafeAgents/Power/Axioms/CountTree.lean`), as `def … : Prop`. The proved claims of Section 4.5
and B4 at one chance event (Section 5.1) are in `SafeAgents/Power/Axioms/CountTreeIndep.lean`.

* `FirstTheoremCountTree`, `FirstTheoremCountTreeN2`: the form of the count (4.3).
* `CountCompatRound` with `countOfIP`: the compatibility with the Round forms (4.4).
* `CountSquareIndep` with `squareCount`, `CountMixIndep` with `mixCount`: independence (4.5).
* `CountProdShort` with `stepTree`: the product of two chains (4.6).

It has no `sorry`.

**Status**: every claim of this file is [open] in Lean; the status line of each says what its
proof needs.
-/

namespace SafeAgents

/-- **Theorem (form of the count)** (the note's Section 4.3): a count that meets (CN0) to (CN5)
on `singletonTreeDomain` is `V_θ = 1 + θ (Ñ − 1)` (`n2CountTheta a ζ θ`) on its admissible pairs,
for some `a > 0`, `ζ > 0`, `θ > 0`.

**Status**: [open] in Lean, [by hand] in the note. The proof needs Lemma M (`lemmaM`) and the
linear solutions of the additive equation (`additive_monotoneOn_linear`), with the tree models
(`FinTree.treeModel`) for the realised multisets; (CN1) follows from (CN0) and (CN2) here
(`axiomCN1_of_CN2`).

The result is the proposition. -/
def FirstTheoremCountTree : Prop :=
  ∀ V : RoundCountObject ℝ, AxiomCN0 V singletonTreeDomain → AxiomCN1 V singletonTreeDomain →
    AxiomCN2 V singletonTreeDomain → AxiomCN3 V singletonTreeDomain →
    AxiomCN4 V singletonTreeDomain → AxiomCN5 V singletonTreeDomain →
    ∃ a ζ θ : ℝ, 0 < a ∧ 0 < ζ ∧ 0 < θ ∧
      ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar)
        (h : Fin n) (s : St), Adm singletonTreeDomain M πr →
        V.val M πr h s = (n2CountTheta a ζ θ).val M πr h s

/-- **Theorem (N2)** (the note's Section 4.3): a count that meets (CN0) to (CN6) on
`singletonTreeDomain` is N2 (`n2Count a ζ`) on its admissible pairs, for some `a > 0`, `ζ > 0`.
Conversely `n2Count a ζ` meets (CN0) to (CN6) (`n2Count_axioms`).

**Status**: [open] in Lean, [by hand] in the note; as `FirstTheoremCountTree`, with (CN6) for
`θ = 1`.

The result is the proposition. -/
def FirstTheoremCountTreeN2 : Prop :=
  ∀ V : RoundCountObject ℝ, AxiomCN0 V singletonTreeDomain → AxiomCN1 V singletonTreeDomain →
    AxiomCN2 V singletonTreeDomain → AxiomCN3 V singletonTreeDomain →
    AxiomCN4 V singletonTreeDomain → AxiomCN5 V singletonTreeDomain →
    AxiomCN6 V singletonTreeDomain →
    ∃ a ζ : ℝ, 0 < a ∧ 0 < ζ ∧
      ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar)
        (h : Fin n) (s : St), Adm singletonTreeDomain M πr →
        V.val M πr h s = (n2Count a ζ).val M πr h s

/-- the count read from individual power with the scale `λ`: `V = 2^(I/λ)`.

* `I`: individual power
* `lam`: the scale `λ`

The result is the count object with the value `2 ^ (I.val M πr h s / lam)`. -/
noncomputable def countOfIP (I : RoundIPObject ℝ) (lam : ℝ) : RoundCountObject ℝ where
  val M πr h s := 2 ^ (I.val M πr h s / lam)

/-- **Theorem (compatibility with the Round forms)** (the note's Section 4.4): with `GACForm`
for `(f, F)` and `IPLogForm` for `(λ, φ)` on `singletonTreeDomain`, the count `2^(I/λ)` meets
(CN1) iff `φ = c′ (f − f 0)^ζ` on `[0, γ_C]` and `f (F (f 0 + t)) = f 0 + α t` on
`[0, f γ_C − f 0]`, for some `ζ > 0`, `α ∈ (0, 1)`, `c′ > 0`, with `γ_C = F (f 1)`.

**Status**: [open] in Lean, [by hand] in the note. The proof needs the profile recursion
(`gac_tree_self`, `gac_tree_off`, `gac_tree_child`), the filling of `[0, γ_C]`
(`gac_tree_fill`), `additive_monotoneOn_linear` and Lemma M (`lemmaM`).

The result is the proposition. -/
def CountCompatRound : Prop :=
  ∀ (C : RoundGACObject ℝ) (I : RoundIPObject ℝ) (f F φ : ℝ → ℝ) (lam : ℝ),
    GACFormWith C singletonTreeDomain f F → 0 < lam → ContinuousOn φ (Set.Icc 0 1) →
    StrictMonoOn φ (Set.Icc 0 1) → φ 0 = 0 → φ 1 = 1 →
    IPSumForm C I singletonTreeDomain φ (fun y => lam * Real.logb 2 y) →
    (AxiomCN1 (countOfIP I lam) singletonTreeDomain ↔
      ∃ ζ α c' : ℝ, 0 < ζ ∧ 0 < α ∧ α < 1 ∧ 0 < c' ∧
        (∀ x ∈ Set.Icc 0 (F (f 1)), φ x = c' * (f x - f 0) ^ ζ) ∧
        ∀ t ∈ Set.Icc 0 (f (F (f 1)) - f 0), f (F (f 0 + t)) = f 0 + α * t)

/-- the count with the local rule `G(q, v) = q² + q (v − 1)`: `V(s) = 1 + ∑_c G(q_c, V(c))`.

The result is the count object. -/
noncomputable def squareCount : RoundCountObject ℝ where
  val M πr h s := M.treeVal πr h (fun m => 1 + (m.map fun p => p.1 ^ 2 + p.1 * (p.2 - 1)).sum) s

/-- **(CN5) is independent** (the note's Section 4.5): `squareCount` meets (CN0) to (CN4) on
`singletonTreeDomain` and fails (CN5).

**Status**: [open] in Lean, [by hand] in the note. (CN0) to (CN4) follow from a local rule
(`axiomCN0_of_localRule` to `axiomCN4_of_localRule`) once `CountLocalRule` is shown as for
`n2Count_localRule`; (CN5) fails on the tree `0 → {1, 2}`, `1 → {3, 4}` with
`(q₁, q₂, q₃, q₄) = (1, ½, ½, ½)` and `(½, 1, 1, 1)`: the goals are the same, the counts are
`11/4` and `13/4`.

The result is the proposition. -/
def CountSquareIndep : Prop :=
  AxiomCN0 squareCount singletonTreeDomain ∧ AxiomCN1 squareCount singletonTreeDomain ∧
    AxiomCN2 squareCount singletonTreeDomain ∧ AxiomCN3 squareCount singletonTreeDomain ∧
    AxiomCN4 squareCount singletonTreeDomain ∧ ¬ AxiomCN5 squareCount singletonTreeDomain

/-- the count `1 + ∑_g a^(k_g) (p_g + p_g²)/2` over the goals of positive depth (the goal at
depth 0 contributes 1).

* `a`: the discount

The result is the count object. -/
noncomputable def mixCount (a : ℝ) : RoundCountObject ℝ where
  val M πr h s := ((M.depthProbs πr h s).map fun kp => a ^ kp.1 * ((kp.2 + kp.2 ^ 2) / 2)).sum

/-- **(CN1) is not implied by (CN0) and (CN5)** (the note's Section 4.5, in the readings on
realised multisets): `mixCount a` meets (CN0) and (CN5) on `singletonTreeDomain` and fails
(CN1). The note's claim that it also meets (CN2), (CN3) and continuity needs readings on the
children of one model: in the readings of the library (CN0) and (CN2) give (CN1)
(`axiomCN1_of_CN2`).

**Status**: [open] in Lean, [by hand]. (CN1) fails at a root with the children `c` (`q = ½`) and
a leaf (`q = ½`), where `c` has two leaves with `q = (1, 0)` or `(4/5, 2/5)`: the pairs agree
(`V(c) = 1 + a`), the counts differ by `a² (2/5 − 3/8)`.

The result is the proposition. -/
def CountMixIndep : Prop :=
  ∀ a : ℝ, 0 < a →
    AxiomCN0 (mixCount a) singletonTreeDomain ∧ AxiomCN5 (mixCount a) singletonTreeDomain ∧
      ¬ AxiomCN1 (mixCount a) singletonTreeDomain

/-- the chain `0 → 1` on `Fin 2`.

The result is a `FinTree (Fin 2)`. -/
def stepTree : FinTree (Fin 2) where
  all := [0, 1]
  all_nodup := by decide
  mem_all := by decide
  par v := if v = 0 then none else some 0
  rank v := if v = 0 then 1 else 0
  rank_lt := by decide

/-- **the product falls short** (the note's Section 4.6): the synchronous product of two chains
`0 → 1` with the aim probability 1 lies in `singletonTreeDomain`, and N2 is `1 + a^ζ` there and
at each factor, so `I = λ ld V` of the product is `λ ld (1 + a^ζ)` short of the sum.

**Status**: [open] in Lean, [by hand]; the same computation for the paper's `I` on
`RoundModel.prodStay` is `limitI_chain_singletons` (`Trial/Power/LimitI.lean`).

The result is the proposition. -/
def CountProdShort : Prop :=
  ∀ a ζ : ℝ, 0 < a → 0 < ζ →
    ((stepTree.treeModel fun _ => 1).prod (stepTree.treeModel fun _ => 1)).SingletonTree ∧
    (n2Count a ζ).val ((stepTree.treeModel fun _ => 1).prod (stepTree.treeModel fun _ => 1))
        (RoundModel.prodPolicy unitPolicy unitPolicy) 0 (0, 0) = 1 + a ^ ζ ∧
    (n2Count a ζ).val (stepTree.treeModel fun _ => 1) unitPolicy 0 0 = 1 + a ^ ζ

end SafeAgents

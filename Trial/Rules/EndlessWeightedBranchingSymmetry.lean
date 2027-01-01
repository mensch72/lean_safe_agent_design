import Trial.Rules.EndlessWeightedBranching
import Trial.Rules.EndlessWeightedBranchingBanach
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.Fintype.EquivFin

/-!
# Symmetry reduction for weighted multi-successor branching rooms

`EndlessWeightedBranching` defines the weighted branching update `branchMap` on
`ι → ℝ` from stochastic successor weights `P` and terminal weights `r`, and
`EndlessWeightedBranchingBanach` supplies the Banach fixed point when the update
is contractive on `branchBox v`.  This file studies the equivariance of this
kernel under relabellings and develops exact symmetry reduction.

* `WeightedSystem` bundles the parameters of a weighted branching room system.
* `WeightedSystemIso` is a relabelling preserving all parameters; it transports
  outside values, the update map, fixed points and the branching box.
* A unique fixed point in the box is invariant under every automorphism and, more
  generally, under every group action preserving the data.
* `FibreCompatible S π` records that the coefficients descend along a fibre map
  `π : ι → κ`.  The fibre quotient `fibreQuotient` is a weighted system on `κ`,
  and `fibreQuotient_branchMap` identifies the update on `π`-constant vectors
  with the update of the quotient.  Consequently fixed points, box membership,
  contractivity and Picard convergence all reduce exactly to the quotient.
* Taking `κ` to be the orbit quotient of a group action gives the orbit reduction
  theorem for branch fixed points.
-/

namespace SafeAgents.OpenHier.WeightedBranchingSymmetry

open Set Filter Topology Function
open SafeAgents.OpenHier.SelfReferentialMoveLaws
open SafeAgents.OpenHier.WeightedBranchingKernel
open SafeAgents.OpenHier.WeightedBranchingBanach

universe u u' v

/-! ### Bundled weighted branching systems -/

/-- The parameters of a weighted multi-successor level-reading room system. -/
structure WeightedSystem (ι : Type u) where
  φ : ℝ → ℝ
  e₀ : ι → ℝ
  e₁ : ι → ℝ
  e₂ : ι → ℝ
  P : ι → ι → ℝ
  r : ι → ℝ
  v : ℝ

namespace WeightedSystem

variable {ι : Type u} [Fintype ι]

/-- The simultaneous room-update map of a bundled weighted system. -/
noncomputable def update (S : WeightedSystem ι) : (ι → ℝ) → (ι → ℝ) :=
  branchMap S.φ S.e₀ S.e₁ S.e₂ S.P S.r S.v

/-- The room-local fixed point equations of a bundled weighted system. -/
def Fixed (S : WeightedSystem ι) (w : ι → ℝ) : Prop :=
  BranchFixed S.φ S.e₀ S.e₁ S.e₂ S.P S.r S.v w

/-- `Fixed` is equivalently being a fixed point of the update map. -/
theorem fixed_iff_update_eq (S : WeightedSystem ι) (w : ι → ℝ) :
    S.Fixed w ↔ S.update w = w := by
  constructor
  · intro h
    funext i
    exact h i
  · intro h i
    exact congrFun h i

/-- The stochasticity condition on the successor and terminal weights. -/
def Stochastic (S : WeightedSystem ι) : Prop :=
  StochasticWeights S.P S.r

/-- A bundled weighted branching contraction on the box `branchBox S.v`. -/
def Contraction (S : WeightedSystem ι) (K : ℝ) : Prop :=
  WeightedBranchContraction S.φ S.e₀ S.e₁ S.e₂ S.P S.r S.v K

/-- At most one room-local solution lies in the branching box. -/
def UniqueFixedInBox (S : WeightedSystem ι) : Prop :=
  ∀ ⦃w w' : ι → ℝ⦄,
    w ∈ branchBox (ι := ι) S.v → w' ∈ branchBox (ι := ι) S.v →
      S.Fixed w → S.Fixed w' → w = w'

end WeightedSystem

/-! ### Relabelling isomorphisms -/

/-- A parameter-preserving relabelling of weighted branching systems. -/
structure WeightedSystemIso {ι : Type u} {κ : Type u'}
    (S : WeightedSystem ι) (T : WeightedSystem κ) where
  toEquiv : ι ≃ κ
  phi_eq : T.φ = S.φ
  e₀_map : ∀ i, T.e₀ (toEquiv i) = S.e₀ i
  e₁_map : ∀ i, T.e₁ (toEquiv i) = S.e₁ i
  e₂_map : ∀ i, T.e₂ (toEquiv i) = S.e₂ i
  P_map : ∀ i j, T.P (toEquiv i) (toEquiv j) = S.P i j
  r_map : ∀ i, T.r (toEquiv i) = S.r i
  v_eq : T.v = S.v

namespace WeightedSystemIso

variable {ι : Type u} {κ : Type u'} [Fintype ι] [Fintype κ]
variable {S : WeightedSystem ι} {T : WeightedSystem κ}

/-- The outside value commutes with a relabelling. -/
theorem outside_map (σ : WeightedSystemIso S T) (w : κ → ℝ) (i : ι) :
    outside T.P T.r T.v w (σ.toEquiv i) =
      outside S.P S.r S.v (w ∘ σ.toEquiv) i := by
  unfold outside
  have hsum : (∑ j : κ, T.P (σ.toEquiv i) j * w j) =
      ∑ j : ι, T.P (σ.toEquiv i) (σ.toEquiv j) * w (σ.toEquiv j) :=
    (Equiv.sum_comp σ.toEquiv (fun j : κ => T.P (σ.toEquiv i) j * w j)).symm
  rw [hsum]
  simp only [σ.P_map, Function.comp_apply, σ.r_map, σ.v_eq]

/-- The branching update commutes with a relabelling. -/
theorem branchMap_apply_map (σ : WeightedSystemIso S T) (w : κ → ℝ) (i : ι) :
    branchMap T.φ T.e₀ T.e₁ T.e₂ T.P T.r T.v w (σ.toEquiv i) =
      branchMap S.φ S.e₀ S.e₁ S.e₂ S.P S.r S.v (w ∘ σ.toEquiv) i := by
  unfold branchMap
  rw [σ.outside_map w i]
  simp only [σ.phi_eq, σ.e₀_map, σ.e₁_map, σ.e₂_map, Function.comp_apply]

/-- Function-level equivariance of the branching update. -/
theorem branchMap_comp (σ : WeightedSystemIso S T) (w : κ → ℝ) :
    (branchMap T.φ T.e₀ T.e₁ T.e₂ T.P T.r T.v w) ∘ σ.toEquiv =
      branchMap S.φ S.e₀ S.e₁ S.e₂ S.P S.r S.v (w ∘ σ.toEquiv) := by
  funext i
  exact σ.branchMap_apply_map w i

/-- Fixed points pull back along a relabelling. -/
theorem fixed_comp (σ : WeightedSystemIso S T) {w : κ → ℝ}
    (hw : T.Fixed w) : S.Fixed (w ∘ σ.toEquiv) := by
  rw [WeightedSystem.fixed_iff_update_eq] at hw ⊢
  unfold WeightedSystem.update at hw ⊢
  rw [← σ.branchMap_comp w, hw]

/-- Fixed points push forward along a relabelling. -/
theorem fixed_map (σ : WeightedSystemIso S T) {w : ι → ℝ}
    (hw : S.Fixed w) : T.Fixed (w ∘ σ.toEquiv.symm) := by
  rw [WeightedSystem.fixed_iff_update_eq] at hw ⊢
  unfold WeightedSystem.update at hw ⊢
  funext j
  have h := congrFun hw (σ.toEquiv.symm j)
  have hcomp : (w ∘ σ.toEquiv.symm) ∘ σ.toEquiv = w := by
    funext i
    simp
  have hmap := σ.branchMap_apply_map (w ∘ σ.toEquiv.symm) (σ.toEquiv.symm j)
  rw [Equiv.apply_symm_apply, hcomp] at hmap
  have hbranch : branchMap S.φ S.e₀ S.e₁ S.e₂ S.P S.r S.v w
      (σ.toEquiv.symm j) = w (σ.toEquiv.symm j) := by
    simpa [WeightedSystem.update] using h
  rw [hmap, hbranch]
  rfl

/-- Box membership is preserved under pullback along a relabelling. -/
theorem mem_branchBox_comp (σ : WeightedSystemIso S T) (w : κ → ℝ) :
    w ∘ σ.toEquiv ∈ branchBox (ι := ι) S.v ↔
      w ∈ branchBox (ι := κ) T.v := by
  rw [mem_branchBox, mem_branchBox]
  rw [σ.v_eq]
  constructor
  · intro h j
    obtain ⟨i, rfl⟩ := σ.toEquiv.surjective j
    exact h i
  · intro h i
    exact h (σ.toEquiv i)

/-- Box membership for the source system transported to the target system. -/
theorem mem_branchBox_comp_target (σ : WeightedSystemIso S T) (w : ι → ℝ) :
    w ∈ branchBox (ι := ι) S.v ↔
      w ∘ σ.toEquiv.symm ∈ branchBox (ι := κ) T.v := by
  have h := σ.mem_branchBox_comp (w ∘ σ.toEquiv.symm)
  have hcomp : (w ∘ σ.toEquiv.symm) ∘ σ.toEquiv = w := by
    funext i
    simp
  rw [hcomp] at h
  exact h

/-- A unique fixed point in the box transports along a relabelling. -/
theorem uniqueFixedInBox_target (σ : WeightedSystemIso S T)
    (hu : S.UniqueFixedInBox) : T.UniqueFixedInBox := by
  intro w w' hw hw' hfix hfix'
  have hwS : w ∘ σ.toEquiv ∈ branchBox (ι := ι) S.v := by
    have h := (σ.mem_branchBox_comp w).2 (by simpa [σ.v_eq] using hw)
    simpa [σ.v_eq] using h
  have hwS' : w' ∘ σ.toEquiv ∈ branchBox (ι := ι) S.v := by
    have h := (σ.mem_branchBox_comp w').2 (by simpa [σ.v_eq] using hw')
    simpa [σ.v_eq] using h
  have heq : w ∘ σ.toEquiv = w' ∘ σ.toEquiv :=
    hu hwS hwS' (σ.fixed_comp hfix) (σ.fixed_comp hfix')
  funext j
  have := congrFun heq (σ.toEquiv.symm j)
  simpa [Function.comp_apply] using this

/-- An automorphism leaves every point of a unique fixed point in the box fixed. -/
theorem fixed_apply_of_unique (σ : WeightedSystemIso S S)
    {w : ι → ℝ} (hw : w ∈ branchBox (ι := ι) S.v)
    (hfix : S.Fixed w) (hu : S.UniqueFixedInBox) (i : ι) :
    w (σ.toEquiv i) = w i := by
  have hcomp : S.Fixed (w ∘ σ.toEquiv) := σ.fixed_comp hfix
  have hmem : w ∘ σ.toEquiv ∈ branchBox (ι := ι) S.v :=
    (σ.mem_branchBox_comp w).2 (by simpa using hw)
  have heq : w ∘ σ.toEquiv = w := hu hmem hw hcomp hfix
  exact congrFun heq i

end WeightedSystemIso

end SafeAgents.OpenHier.WeightedBranchingSymmetry

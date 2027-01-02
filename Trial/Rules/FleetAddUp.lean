import Trial.Rules.TeamHarm
import Trial.Rules.TeamExamples
import Trial.Rules.HierTeamArranged
import Trial.Rules.HierTeamReal

/-!
# When single limits add up

A plan is given, and each robot either keeps to it or leaves it. `D S` is the damage if exactly
the robots in `S` leave. Two ways to charge a robot for the rise of damage when it leaves are
compared:

* **given what the others do**: at a set `S` that leaves, robot `i` is charged
  `D S - D (S.erase i)`;
* **from where we stand**: at a set `T` that has left already, robot `i` is charged
  `D (T ∪ {i}) - D T`.

The first charges cover the whole rise `D S - D T` for every `T ⊆ S` exactly if damage is
supermodular (harms reinforce each other). The second charges do so exactly if damage is
submodular (harms saturate). Two two-robot examples show the failure at the start: when two
robots are needed for the harm the second kind charges nobody, and when one is enough the first
kind charges nobody. The charge by an arrangement, the greatest rise whatever the others do,
always covers the rise.
-/

namespace SafeAgents.FleetAddUp

open Finset
open Responsibility (lmax)

section SetCharges

variable {Rb : Type} [Fintype Rb] [DecidableEq Rb]

/-! ### Definitions -/

/-- **Harms reinforce each other**: damage is supermodular if two sets of leavers together have
at least the damage the two sets have apart. -/
def Supermodular (D : Finset Rb → ℝ) : Prop :=
  ∀ S T : Finset Rb, D S + D T ≤ D (S ∪ T) + D (S ∩ T)

/-- **Harms saturate**: damage is submodular if two sets of leavers together have at most the
damage the two sets have apart. -/
def Submodular (D : Finset Rb → ℝ) : Prop :=
  ∀ S T : Finset Rb, D (S ∪ T) + D (S ∩ T) ≤ D S + D T

/-- **The charge given what the others do**: when all of `S` leave and robot `i` is in `S`, its
leaving adds `D S - D (S.erase i)` to the damage. -/
def chargeGiven (D : Finset Rb → ℝ) (S : Finset Rb) (i : Rb) : ℝ :=
  D S - D (S.erase i)

/-- **The charge from where we stand**: when `T` have left already and robot `i` is not in `T`,
its leaving adds `D (T ∪ {i}) - D T` to the damage. -/
def chargeHere (D : Finset Rb → ℝ) (T : Finset Rb) (i : Rb) : ℝ :=
  D (insert i T) - D T

/-- **The charge by an arrangement**: the greatest rise of the damage that robot `i` can cause
whatever the others do, and not less than `0`. -/
noncomputable def chargeArranged (D : Finset Rb → ℝ) (i : Rb) : ℝ :=
  max 0 (lmax (fun A : Finset Rb => D (insert i A) - D A)
    ((Finset.univ.filter fun A : Finset Rb => i ∉ A).toList))

/-! ### Two characterizations on pairs -/

omit [Fintype Rb] in
/-- Supermodularity on all pairs of sets says that on every pair of single robots the damage
reinforces itself. -/
theorem pair_supermodular {D : Finset Rb → ℝ} (h : Supermodular D) {T : Finset Rb} {i j : Rb}
    (hij : i ≠ j) :
    D (insert i T) + D (insert j T) ≤ D (insert i (insert j T)) + D T := by
  have h1 := h (insert i T) (insert j T)
  have hun : insert i T ∪ insert j T = insert i (insert j T) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_insert]
    tauto
  have hin : insert i T ∩ insert j T = T := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert]
    constructor
    · intro hx
      rcases hx.1 with rfl | hxT
      · rcases hx.2 with rfl | hxT
        · exact (hij rfl).elim
        · exact hxT
      · exact hxT
    · intro hx
      exact ⟨Or.inr hx, Or.inr hx⟩
  rw [hun, hin] at h1
  linarith

omit [Fintype Rb] in
/-- Submodularity on all pairs of sets says that on every pair of single robots the damage
saturates. -/
theorem pair_submodular {D : Finset Rb → ℝ} (h : Submodular D) {T : Finset Rb} {i j : Rb}
    (hij : i ≠ j) :
    D (insert i (insert j T)) + D T ≤ D (insert i T) + D (insert j T) := by
  have h1 := h (insert i T) (insert j T)
  have hun : insert i T ∪ insert j T = insert i (insert j T) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_insert]
    tauto
  have hin : insert i T ∩ insert j T = T := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert]
    constructor
    · intro hx
      rcases hx.1 with rfl | hxT
      · rcases hx.2 with rfl | hxT
        · exact (hij rfl).elim
        · exact hxT
      · exact hxT
    · intro hx
      exact ⟨Or.inr hx, Or.inr hx⟩
  rw [hun, hin] at h1
  linarith

/-! ### Local forms and marginal monotonicity -/

/-- **Local reinforcing harm**: adding two distinct robots to a set does at least as much damage
as adding them separately. The two robots are required to be new to the set. -/
def LocalSupermodular (D : Finset Rb → ℝ) : Prop :=
  ∀ T : Finset Rb, ∀ i j : Rb, i ∉ T → j ∉ T → i ≠ j →
    D (insert i T) + D (insert j T) ≤ D (insert i (insert j T)) + D T

/-- **Local saturating harm**: adding two distinct new robots together does at most as much damage
as adding them separately. -/
def LocalSubmodular (D : Finset Rb → ℝ) : Prop :=
  ∀ T : Finset Rb, ∀ i j : Rb, i ∉ T → j ∉ T → i ≠ j →
    D (insert i (insert j T)) + D T ≤ D (insert i T) + D (insert j T)

/-- The three coverage predicates say that the charges of the robots in `S \ T` pay for all the
additional damage from `T` to `S`. -/
def CoversGiven (D : Finset Rb → ℝ) : Prop :=
  ∀ S T : Finset Rb, T ⊆ S →
    D S - D T ≤ ∑ i ∈ S \ T, chargeGiven D S i

/-- Coverage by charges assessed at the already departed set `T`. -/
def CoversHere (D : Finset Rb → ℝ) : Prop :=
  ∀ S T : Finset Rb, T ⊆ S →
    D S - D T ≤ ∑ i ∈ S \ T, chargeHere D T i

/-- Coverage by the greatest possible marginal charge of each robot. -/
def CoversArranged (D : Finset Rb → ℝ) : Prop :=
  ∀ S T : Finset Rb, T ⊆ S →
    D S - D T ≤ ∑ i ∈ S \ T, chargeArranged D i

omit [Fintype Rb] in
/-- Global reinforcing harm implies its local two-robot form. -/
theorem localSupermodular_of_supermodular {D : Finset Rb → ℝ} (h : Supermodular D) :
    LocalSupermodular D := by
  intro T i j _ _ hij
  exact pair_supermodular h hij

omit [Fintype Rb] in
/-- Global saturating harm implies its local two-robot form. -/
theorem localSubmodular_of_submodular {D : Finset Rb → ℝ} (h : Submodular D) :
    LocalSubmodular D := by
  intro T i j _ _ hij
  exact pair_submodular h hij

omit [Fintype Rb] in
/-- With local reinforcing harm, a robot's marginal damage does not decrease when the other
robots already present increase. -/
theorem marginal_mono_of_localSupermodular {D : Finset Rb → ℝ}
    (hD : LocalSupermodular D) {A B : Finset Rb} {i : Rb}
    (hAB : A ⊆ B) (hiB : i ∉ B) :
    D (insert i A) - D A ≤ D (insert i B) - D B := by
  have key : ∀ C U : Finset Rb, Disjoint C U → i ∉ C ∪ U →
      D (insert i C) - D C ≤ D (insert i (C ∪ U)) - D (C ∪ U) := by
    intro C U
    induction U using Finset.induction_on with
    | empty => intros; simp
    | insert j U hjU ih =>
      intro hdisj hi
      rw [Finset.disjoint_insert_right] at hdisj
      rcases hdisj with ⟨hjC, hdisj⟩
      have hiC : i ∉ C := by
        intro hiC
        exact hi (by simp [hiC])
      have hij : i ≠ j := by
        intro e
        subst j
        exact hi (by simp)
      have hiU : i ∉ U := by
        intro hiU
        exact hi (by simp [hiU])
      have h1 := ih hdisj (by simp [hiC, hiU])
      have h2 := hD (C ∪ U) i j (by simp [hiC, hiU]) (by simp [hjC, hjU]) hij
      rw [Finset.union_insert]
      linarith
  have hdisj : Disjoint A (B \ A) := by
    rw [Finset.disjoint_left]
    intro x hxA hx
    exact (Finset.mem_sdiff.1 hx).2 hxA
  have h := key A (B \ A) hdisj (by rwa [Finset.union_sdiff_of_subset hAB])
  rwa [Finset.union_sdiff_of_subset hAB] at h

omit [Fintype Rb] in
/-- With local saturating harm, a robot's marginal damage does not increase when the other robots
already present increase. -/
theorem marginal_anti_of_localSubmodular {D : Finset Rb → ℝ}
    (hD : LocalSubmodular D) {A B : Finset Rb} {i : Rb}
    (hAB : A ⊆ B) (hiB : i ∉ B) :
    D (insert i B) - D B ≤ D (insert i A) - D A := by
  have hneg : LocalSupermodular (fun S => -D S) := by
    intro T i j hi hj hij
    have h := hD T i j hi hj hij
    dsimp only
    linarith
  have h := marginal_mono_of_localSupermodular hneg hAB hiB
  linarith

omit [Fintype Rb] in
/-- Local reinforcing harm implies the union/intersection inequality, by adding the robots in
`A \ B` one at a time and comparing their marginals. -/
theorem supermodular_of_localSupermodular {D : Finset Rb → ℝ}
    (hD : LocalSupermodular D) : Supermodular D := by
  have key : ∀ C B U : Finset Rb, C ⊆ B → Disjoint C U → Disjoint B U →
      D (C ∪ U) - D C ≤ D (B ∪ U) - D B := by
    intro C B U hCB
    induction U using Finset.induction_on with
    | empty => intros; simp
    | insert i U hiU ih =>
      intro hdisjC hdisjB
      rw [Finset.disjoint_insert_right] at hdisjC hdisjB
      rcases hdisjC with ⟨hiC, hdisjC⟩
      rcases hdisjB with ⟨hiB, hdisjB⟩
      have h1 := ih hdisjC hdisjB
      have h2 := marginal_mono_of_localSupermodular hD
        (A := C ∪ U) (B := B ∪ U) (i := i)
        (Finset.union_subset_union hCB (Subset.rfl)) (by simp [hiB, hiU])
      simp only [Finset.union_insert]
      linarith
  intro A B
  have hdisjC : Disjoint (A ∩ B) (A \ B) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact (Finset.mem_sdiff.1 hx').2 (Finset.mem_inter.1 hx).2
  have hdisjB : Disjoint B (A \ B) := by
    rw [Finset.disjoint_left]
    intro x hxB hx
    exact (Finset.mem_sdiff.1 hx).2 hxB
  have h := key (A ∩ B) B (A \ B) (Finset.inter_subset_right) hdisjC hdisjB
  have hCA : (A ∩ B) ∪ (A \ B) = A := by
    rw [Finset.union_comm]
    exact Finset.sdiff_union_inter A B
  have hBA : B ∪ (A \ B) = A ∪ B := by
    rw [Finset.union_comm]
    exact Finset.sdiff_union_self_eq_union
  rw [hCA, hBA] at h
  linarith

omit [Fintype Rb] in
/-- Local saturating harm implies the global union/intersection inequality. -/
theorem submodular_of_localSubmodular {D : Finset Rb → ℝ}
    (hD : LocalSubmodular D) : Submodular D := by
  have hneg : LocalSupermodular (fun S => -D S) := by
    intro T i j hi hj hij
    have h := hD T i j hi hj hij
    dsimp only
    linarith
  intro A B
  have h := supermodular_of_localSupermodular hneg A B
  linarith

/-! ### The two exact characterizations -/

omit [Fintype Rb] in
/-- If final-set marginal charges always cover, the local two-robot inequality for reinforcing
harm follows by taking exactly two new robots. -/
theorem localSupermodular_of_coversGiven {D : Finset Rb → ℝ}
    (hD : CoversGiven D) : LocalSupermodular D := by
  intro T i j hi hj hij
  let U : Finset Rb := {i, j}
  have hdisj : Disjoint T U := by
    simp [U, hi, hj]
  have h := hD (T ∪ U) T Finset.subset_union_left
  rw [Finset.union_sdiff_cancel_left hdisj, Finset.sum_pair hij] at h
  have hUnion : T ∪ U = insert i (insert j T) := by
    simp [U, Finset.union_insert]
  have hiErase : (insert i (insert j T)).erase i = insert j T := by
    apply Finset.erase_insert
    simp [hi, hij]
  have hjErase : (insert i (insert j T)).erase j = insert i T := by
    rw [Finset.erase_insert_of_ne hij, Finset.erase_insert hj]
  unfold chargeGiven at h
  rw [hUnion, hiErase, hjErase] at h
  linarith

omit [Fintype Rb] in
/-- If charges at the present set always cover, the local two-robot inequality for saturating
harm follows by taking exactly two new robots. -/
theorem localSubmodular_of_coversHere {D : Finset Rb → ℝ}
    (hD : CoversHere D) : LocalSubmodular D := by
  intro T i j hi hj hij
  let U : Finset Rb := {i, j}
  have hdisj : Disjoint T U := by
    simp [U, hi, hj]
  have h := hD (T ∪ U) T Finset.subset_union_left
  rw [Finset.union_sdiff_cancel_left hdisj, Finset.sum_pair hij] at h
  have hUnion : T ∪ U = insert i (insert j T) := by
    simp [U, Finset.union_insert]
  unfold chargeHere at h
  rw [hUnion] at h
  linarith

omit [Fintype Rb] in
/-- Final-set marginal charges cover every rise in damage when harm reinforces itself. -/
theorem coversGiven_of_supermodular {D : Finset Rb → ℝ}
    (hD : Supermodular D) : CoversGiven D := by
  have key : ∀ T U : Finset Rb, Disjoint T U →
      D (T ∪ U) - D T ≤ ∑ j ∈ U, chargeGiven D (T ∪ U) j := by
    intro T U
    induction U using Finset.induction_on with
    | empty => intros; simp
    | insert i U hiU ih =>
      intro hdisj
      rw [Finset.disjoint_insert_right] at hdisj
      rcases hdisj with ⟨hiT, hdisj⟩
      have h1 := ih hdisj
      have hiS : i ∉ T ∪ U := by simp [hiT, hiU]
      have hci : chargeGiven D (insert i (T ∪ U)) i =
          D (insert i (T ∪ U)) - D (T ∪ U) := by
        unfold chargeGiven
        rw [Finset.erase_insert hiS]
      have hj : ∀ j ∈ U, chargeGiven D (T ∪ U) j ≤
          chargeGiven D (insert i (T ∪ U)) j := by
        intro j hjU
        have hjS : j ∈ T ∪ U := Finset.mem_union_right T hjU
        have h := marginal_mono_of_localSupermodular
          (localSupermodular_of_supermodular hD)
          (A := (T ∪ U).erase j) (B := (insert i (T ∪ U)).erase j) (i := j)
          (Finset.erase_subset_erase j (Finset.subset_insert i (T ∪ U)))
          (Finset.notMem_erase j (insert i (T ∪ U)))
        rw [Finset.insert_erase hjS,
          Finset.insert_erase (Finset.mem_insert_of_mem hjS)] at h
        exact h
      simp only [Finset.union_insert, Finset.sum_insert hiU]
      rw [hci]
      have hsum := Finset.sum_le_sum hj
      linarith
  intro S T hTS
  have hdisj : Disjoint T (S \ T) := by
    rw [Finset.disjoint_left]
    intro x hxT hx
    exact (Finset.mem_sdiff.1 hx).2 hxT
  have h := key T (S \ T) hdisj
  have hUnion : T ∪ (S \ T) = S := by
    rw [Finset.union_comm]
    exact Finset.sdiff_union_of_subset hTS
  rwa [hUnion] at h

omit [Fintype Rb] in
/-- Charges assessed at the present set cover every rise in damage when harm saturates. -/
theorem coversHere_of_submodular {D : Finset Rb → ℝ}
    (hD : Submodular D) : CoversHere D := by
  have key : ∀ T U : Finset Rb, Disjoint T U →
      D (T ∪ U) - D T ≤ ∑ j ∈ U, chargeHere D T j := by
    intro T U
    induction U using Finset.induction_on with
    | empty => intros; simp
    | insert i U hiU ih =>
      intro hdisj
      rw [Finset.disjoint_insert_right] at hdisj
      rcases hdisj with ⟨hiT, hdisj⟩
      have h1 := ih hdisj
      have hiS : i ∉ T ∪ U := by simp [hiT, hiU]
      have hi := marginal_anti_of_localSubmodular
        (localSubmodular_of_submodular hD)
        (A := T) (B := T ∪ U) (i := i) Finset.subset_union_left hiS
      simp only [Finset.union_insert, Finset.sum_insert hiU]
      unfold chargeHere at hi h1 ⊢
      linarith
  intro S T hTS
  have hdisj : Disjoint T (S \ T) := by
    rw [Finset.disjoint_left]
    intro x hxT hx
    exact (Finset.mem_sdiff.1 hx).2 hxT
  have h := key T (S \ T) hdisj
  have hUnion : T ∪ (S \ T) = S := by
    rw [Finset.union_comm]
    exact Finset.sdiff_union_of_subset hTS
  rwa [hUnion] at h

omit [Fintype Rb] in
/-- **Given what the others do**: the final-set marginal charges cover every `D S - D T` exactly
when damage is supermodular. -/
theorem coversGiven_iff_supermodular (D : Finset Rb → ℝ) :
    CoversGiven D ↔ Supermodular D := by
  constructor
  · exact fun h => supermodular_of_localSupermodular (localSupermodular_of_coversGiven h)
  · exact coversGiven_of_supermodular

omit [Fintype Rb] in
/-- **From where we stand**: charges at the already departed set cover every `D S - D T` exactly
when damage is submodular. -/
theorem coversHere_iff_submodular (D : Finset Rb → ℝ) :
    CoversHere D ↔ Submodular D := by
  constructor
  · exact fun h => submodular_of_localSubmodular (localSubmodular_of_coversHere h)
  · exact coversHere_of_submodular

/-! ### Arrangement charges, and the two zero-charge examples -/

/-- Every marginal rise of one robot is at most its arrangement charge, since the latter maximizes
over all sets of other robots. -/
theorem marginal_le_chargeArranged (D : Finset Rb → ℝ) {A : Finset Rb} {i : Rb}
    (hi : i ∉ A) : D (insert i A) - D A ≤ chargeArranged D i := by
  unfold chargeArranged
  exact (Responsibility.le_lmax (a := A) (fun B : Finset Rb => D (insert i B) - D B)
    (Finset.mem_toList.2 (by simp [hi]))).trans (le_max_right _ _)

/-- **An arrangement always covers**: no modularity, monotonicity, or nonnegativity assumption on
`D` is needed. Telescoping from `T` to `S` bounds each step by the corresponding greatest rise. -/
theorem coversArranged_always (D : Finset Rb → ℝ) : CoversArranged D := by
  have key : ∀ T U : Finset Rb, Disjoint T U →
      D (T ∪ U) - D T ≤ ∑ j ∈ U, chargeArranged D j := by
    intro T U
    induction U using Finset.induction_on with
    | empty => intros; simp
    | insert i U hiU ih =>
      intro hdisj
      rw [Finset.disjoint_insert_right] at hdisj
      rcases hdisj with ⟨hiT, hdisj⟩
      have h1 := ih hdisj
      have hiS : i ∉ T ∪ U := by simp [hiT, hiU]
      have hi := marginal_le_chargeArranged D hiS
      simp only [Finset.union_insert, Finset.sum_insert hiU]
      linarith
  intro S T hTS
  have hdisj : Disjoint T (S \ T) := by
    rw [Finset.disjoint_left]
    intro x hxT hx
    exact (Finset.mem_sdiff.1 hx).2 hxT
  have h := key T (S \ T) hdisj
  have hUnion : T ∪ (S \ T) = S := by
    rw [Finset.union_comm]
    exact Finset.sdiff_union_of_subset hTS
  rwa [hUnion] at h

/-- Damage occurs exactly when every robot in the required set `R` has left the plan. -/
def allNeededDamage (R S : Finset Rb) : ℝ :=
  if R ⊆ S then 1 else 0

/-- Damage occurs when at least one robot has left the plan: one robot is enough. -/
def doorDamage (S : Finset Rb) : ℝ :=
  if S.Nonempty then 1 else 0

omit [Fintype Rb] in
/-- If at least two particular robots are needed, present-set charges at the start are all zero,
although the damage from nobody leaving to everybody in `R` leaving is one. -/
theorem allNeededDamage_nobody_charged {R : Finset Rb} (hR : 2 ≤ R.card) :
    allNeededDamage R R - allNeededDamage R ∅ = 1 ∧
      ∑ i ∈ R, chargeHere (allNeededDamage R) ∅ i = 0 := by
  have h0 : ¬R ⊆ ∅ := by
    intro h
    have hc : R.card ≤ (∅ : Finset Rb).card := Finset.card_le_card h
    rw [Finset.card_empty] at hc
    omega
  have h1 : ∀ i : Rb, ¬R ⊆ {i} := by
    intro i h
    have hc : R.card ≤ ({i} : Finset Rb).card := Finset.card_le_card h
    rw [Finset.card_singleton] at hc
    omega
  constructor
  · simp [allNeededDamage, h0]
  · apply Finset.sum_eq_zero
    intro i _
    simp [chargeHere, allNeededDamage, h0, h1 i]

omit [Fintype Rb] in
/-- When one robot is enough, a final-set marginal charge is zero if another robot remains. -/
theorem doorDamage_chargeGiven_zero {S : Finset Rb} {i j : Rb}
    (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) :
    chargeGiven doorDamage S i = 0 := by
  have hS : S.Nonempty := ⟨i, hi⟩
  have hSi : (S.erase i).Nonempty :=
    ⟨j, Finset.mem_erase.2 ⟨hij.symm, hj⟩⟩
  simp [chargeGiven, doorDamage, hS, hSi]

/-- The two-robot door attains the responsibility void: damage rises by one while both final-set
marginal charges sum to zero. -/
theorem doorDamage_bool_nobody_charged :
    doorDamage ({false, true} : Finset Bool) - doorDamage (∅ : Finset Bool) = 1 ∧
      ∑ i ∈ ({false, true} : Finset Bool),
        chargeGiven doorDamage ({false, true} : Finset Bool) i = 0 := by
  constructor
  · norm_num [doorDamage]
  · rw [Finset.sum_pair (by decide : false ≠ true)]
    rw [doorDamage_chargeGiven_zero (i := false) (j := true) (by simp) (by simp) (by decide),
      doorDamage_chargeGiven_zero (i := true) (j := false) (by simp) (by simp) (by decide)]
    norm_num

end SetCharges

/-! ### Whole-play probability corollary -/

section Probability

open Hierarchy Constrained OpenHier

variable {H A Rb Act B Γ Θ ι J : Type} {St : ι → Type}
  {T : Team H A Rb Act B Γ Θ ι St} [Fintype Rb] [DecidableEq Rb] [DecidableEq Act]
  {d : Sit ι St → Rb → Act} {u : Rb → J → ℝ}
  {y : J → Sit ι St → Rb → (Act → ℝ) → ℝ}
  {f : (Rb → J → ℕ) → Sit ι St → Rb → (Act → ℝ) × (J → ℕ)}

/-- **The fleet promise for harm**: if every robot can afford its lottery and pays at least its
charge in the harm account, the real chance of the harmful outcome is at most the chance under the
default plan plus what all the accounts hold. This is the harm component of
`Team.Affords.promise`; `h`, `hT`, `hS`, `hO`, `hd`, `hu`, `hy`, and `hm` are respectively
affordability, lawful teams and chances, valid orders, a plan on the menus, nonnegative account
units, payment of the charges, and accounts no larger than their initial contents. -/
theorem affords_harmChance_le_plan_add_accounts [Fintype H] [Nonempty H]
    (h : T.Affords u y f) (hT : T.Ok) (hS : T.hier.Sound)
    {o : Rb} (hO : (T.robot o).OrdersOk) (hξ : 0 < T.hier.par.ξ) (hη : 0 < T.hier.par.η)
    (hd : ∀ s, T.hier.Moves s → d s ∈ T.hier.base.menuAt s) (hu : ∀ i j, 0 ≤ u i j)
    {acc : H ⊕ Limit → J}
    (hy : ∀ j s, T.hier.Moves s → ∀ i, ∀ r ∈ lawsOn (T.menu s i).toList,
      lotCharge (T.menu s) ((T.robot o).lotCost d j s) (d s) i r ≤ y (acc j) s i r)
    {m₀ : Rb → J → ℕ} {δ : ℝ} (hδ : δ < 1)
    (hm₀ : ∀ h, ∑ i, u i (acc (.inl h)) * m₀ i (acc (.inl h)) ≤ δ) (s : Sit ι St)
    {m : Rb → J → ℕ} (hm : ∀ i j, m i j ≤ m₀ i j) :
    T.hier.endMem (fun m s _ => Team.spent f m s) (Team.lots f) (T.robot o).harmEnd s m ≤
      (T.robot o).harmChance (keepTo d) s +
        ∑ i, u i (acc (.inr .harm)) * m i (acc (.inr .harm)) := by
  exact (Team.Affords.promise h hT hS hO hξ hη hd hu hy hδ hm₀ s hm).2.2.2

end Probability

end SafeAgents.FleetAddUp

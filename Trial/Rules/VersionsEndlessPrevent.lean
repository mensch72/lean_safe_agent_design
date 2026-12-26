import Trial.Rules.VersionsEndlessHold

/-!
# What the overseer can prevent where situations recur: recursion and continuity

`HierProposal.canHold` (`Trial/Rules/VersionsEndlessHold.lean`) is the greatest chance, over the
overseer's strategies, that a play on a hierarchy of models never ends in a cell, while the robot
goes on with its policy. The play may go on for ever.

* **`canHold_step`**, **`canHold_greatest`**: it solves the recursion of `HierProposal.canPrevent`,
  and it is the greatest solution with values at most 1.
* **`canHold_continuous`**: this chance has no discount. It depends continuously on the robot's
  policy as long as every action of a menu keeps a positive probability; else it may jump
  (`Trial/Rules/VersionsStayJump.lean`).
* **`HierProposal.holdLack`**: `M(s)`, what the overseer cannot prevent, from these chances, as in
  `HierProposal.unprevented`; **`holdLack_continuous`**, **`holdLack_range`**.

Definition: `HierProposal.holdLack`.
-/

namespace SafeAgents

open Hierarchy Constrained

variable {H A Ar B Γ Θ ι : Type} {St : ι → Type}

namespace HierProposal

/-- **`M(s)`, what the overseer cannot prevent, where situations recur**: the deficit of these
capabilities over the cells, as in `HierProposal.unprevented`.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data
* `F`: the set
* `κ`: the exponent
* `ε`: the floor of the capabilities, a small positive number
* `p`: the policy
* `s`: the situation

The result is a number; it is 0 if every cell can be prevented for sure. -/
noncomputable def holdLack (D : HierProposal H A Ar B Γ Θ ι St) (F : Finset (Sit ι St)) (κ : ℕ)
    (ε : ℝ) (p : Sit ι St → Ar → ℝ) (s : Sit ι St) : ℝ :=
  Steerability.deficit κ (D.cells.map fun c => max ε (D.canHold F c p s))

variable {D : HierProposal H A Ar B Γ Θ ι St} {F : Finset (Sit ι St)}

section

variable (hS : D.hier.Sound) (hF : D.Remains F) (hO : D.OrdersLaw F)

include hS hF hO

/-- **The capability solves the recursion.**

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`, `F`: the data and the set (implicit)
* `hS`, `hF`, `hO`: the signs of the data of the metric; a play does not leave the set; the moves
  under an order are probabilities
* `c`: the cell
* `p`, `hp`: a policy that gives laws on the menus (the first implicit)
* `s`: a situation of the set

The result is an equation at every situation of the set. -/
theorem canHold_step (c : Sit ι St → Bool) {p : Sit ι St → Ar → ℝ} (hp : D.hier.LawsIn F p) :
    ∀ s ∈ F, D.canHold F c p s = D.holdStep c p (D.canHold F c p) s := fun s hs => by
  have h := StayGame.stay_step (holdGame_ok hS hF hO (X := Unit) (q := fun _ => p) (fun _ => hp)
    (fun _ _ _ => continuous_const) c) () s hs
  rw [StayGame.pull_stay] at h
  exact h.trans (holdGame_step (F := F) c p (D.canHold F c p) s)

/-- **It is the greatest solution with values at most 1**: what one step does not lower is at most
the capability.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`, `F`: the data and the set (implicit)
* `hS`, `hF`, `hO`: the signs of the data of the metric; a play does not leave the set; the moves
  under an order are probabilities
* `c`: the cell
* `p`, `hp`: a policy that gives laws on the menus (the first implicit)
* `v`, `h1`, `h2`: values at most 1 that one step does not lower (the first implicit)
* `s`: a situation of the set

The result is an inequality at every situation of the set. -/
theorem canHold_greatest (c : Sit ι St → Bool) {p : Sit ι St → Ar → ℝ} (hp : D.hier.LawsIn F p)
    {v : Sit ι St → ℝ} (h1 : ∀ s ∈ F, v s ≤ 1) (h2 : ∀ s ∈ F, v s ≤ D.holdStep c p v s) :
    ∀ s ∈ F, v s ≤ D.canHold F c p s := fun s hs => by
  have h := StayGame.le_stay (holdGame_ok hS hF hO (X := Unit) (q := fun _ => p) (fun _ => hp)
    (fun _ _ _ => continuous_const) c) () h1
    (fun s hs => (h2 s hs).trans_eq (holdGame_step (F := F) c p v s).symm) s hs
  rwa [StayGame.pull_stay] at h

/-- The capability is a number between 0 and 1.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`, `F`: the data and the set (implicit)
* `hS`, `hF`, `hO`: the signs of the data of the metric; a play does not leave the set; the moves
  under an order are probabilities
* `c`: the cell
* `p`, `hp`: a policy that gives laws on the menus (the first implicit)
* `s`: a situation of the set

The result is a pair of inequalities at every situation of the set. -/
theorem canHold_range (c : Sit ι St → Bool) {p : Sit ι St → Ar → ℝ} (hp : D.hier.LawsIn F p) :
    ∀ s ∈ F, 0 ≤ D.canHold F c p s ∧ D.canHold F c p s ≤ 1 := fun s hs => by
  have h := StayGame.stay_range (holdGame_ok hS hF hO (X := Unit) (q := fun _ => p) (fun _ => hp)
    (fun _ _ _ => continuous_const) c) () s hs
  rwa [StayGame.pull_stay] at h

/-- **The capability depends continuously on the policy, as long as every action keeps a chance.**

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`, `F`: the data and the set (implicit)
* `hS`, `hF`, `hO`: the signs of the data of the metric; a play does not leave the set; the moves
  under an order are probabilities
* `X`, `[TopologicalSpace X]`: the parameters and their topology (implicit)
* `q`, `hq`, `hc`: a policy for each parameter, with laws on the menus, continuous in the parameter
  (the first implicit)
* `h0`: every action of a menu has a positive probability
* `c`: the cell
* `s`: a situation of the set

The result is continuity in the parameter at every situation of the set. -/
theorem canHold_continuous {X : Type} [TopologicalSpace X] {q : X → Sit ι St → Ar → ℝ}
    (hq : ∀ x, D.hier.LawsIn F (q x)) (hc : ∀ s ∈ F, ∀ a, Continuous fun x => q x s a)
    (h0 : ∀ x, ∀ s ∈ F, D.hier.Moves s → ∀ a ∈ D.hier.base.menuAt s, 0 < q x s a)
    (c : Sit ι St → Bool) : ∀ s ∈ F, Continuous fun x => D.canHold F c (q x) s := fun s hs => by
  have h := StayGame.stay_continuous (holdGame_ok hS hF hO hq hc c)
    (holdGame_reach hS hF hO h0 c) s hs
  have e : (fun x => D.canHold F c (q x) s) = fun x => ((D.holdGame F c).pull q).stay x s :=
    funext fun x => (congrFun (StayGame.pull_stay _ q x) s).symm
  rw [e]
  exact h

/-- **What the overseer cannot prevent depends continuously on the policy, as long as every action
keeps a chance.**

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`, `F`: the data and the set (implicit)
* `hS`, `hF`, `hO`: the signs of the data of the metric; a play does not leave the set; the moves
  under an order are probabilities
* `κ`, `ε`, `hε`: the exponent and the floor, positive (`ε` implicit)
* `X`, `[TopologicalSpace X]`: the parameters and their topology (implicit)
* `q`, `hq`, `hc`: a policy for each parameter, with laws on the menus, continuous in the parameter
  (the first implicit)
* `h0`: every action of a menu has a positive probability
* `s`: a situation of the set

The result is continuity in the parameter at every situation of the set. -/
theorem holdLack_continuous (κ : ℕ) {ε : ℝ} (hε : 0 < ε) {X : Type} [TopologicalSpace X]
    {q : X → Sit ι St → Ar → ℝ} (hq : ∀ x, D.hier.LawsIn F (q x))
    (hc : ∀ s ∈ F, ∀ a, Continuous fun x => q x s a)
    (h0 : ∀ x, ∀ s ∈ F, D.hier.Moves s → ∀ a ∈ D.hier.base.menuAt s, 0 < q x s a) :
    ∀ s ∈ F, Continuous fun x => D.holdLack F κ ε (q x) s := fun s hs => by
  unfold holdLack Steerability.deficit
  simp only [List.map_map]
  refine continuous_list_sum _ fun c _ => ?_
  have h1 : Continuous fun x => max ε (D.canHold F c (q x) s) :=
    continuous_const.max (canHold_continuous hS hF hO hq hc h0 c s hs)
  exact ((h1.inv₀ fun x => (hε.trans_le (le_max_left _ _)).ne').pow κ).sub continuous_const

/-- **What the overseer cannot prevent lies between 0 and a number that no policy changes.**

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`, `F`: the data and the set (implicit)
* `hS`, `hF`, `hO`: the signs of the data of the metric; a play does not leave the set; the moves
  under an order are probabilities
* `κ`, `ε`, `hε`, `h1`: the exponent and the floor, positive and at most 1 (`ε` implicit)
* `p`, `hp`: a policy that gives laws on the menus (the first implicit)
* `s`: a situation of the set

The result is a pair of inequalities at every situation of the set. -/
theorem holdLack_range (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (h1 : ε ≤ 1) {p : Sit ι St → Ar → ℝ}
    (hp : D.hier.LawsIn F p) : ∀ s ∈ F, 0 ≤ D.holdLack F κ ε p s ∧
      D.holdLack F κ ε p s ≤ D.cells.length * ε⁻¹ ^ κ := fun s hs => by
  unfold holdLack Steerability.deficit
  rw [List.map_map]
  have h : ∀ c : Sit ι St → Bool, 0 ≤ (max ε (D.canHold F c p s))⁻¹ ^ κ - 1 ∧
      (max ε (D.canHold F c p s))⁻¹ ^ κ - 1 ≤ ε⁻¹ ^ κ := fun c => by
    have h2 : 0 < max ε (D.canHold F c p s) := hε.trans_le (le_max_left _ _)
    have h3 : max ε (D.canHold F c p s) ≤ 1 := max_le h1 (canHold_range hS hF hO c hp s hs).2
    have h4 : (1 : ℝ) ≤ (max ε (D.canHold F c p s))⁻¹ ^ κ := one_le_pow₀ ((one_le_inv₀ h2).2 h3)
    have h5 : (max ε (D.canHold F c p s))⁻¹ ^ κ ≤ ε⁻¹ ^ κ :=
      pow_le_pow_left₀ (inv_nonneg.2 h2.le) (inv_anti₀ hε (le_max_left _ _)) κ
    exact ⟨sub_nonneg.2 h4, by linarith⟩
  constructor
  · exact List.sum_nonneg fun y hy => by
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 hy
      exact (h c).1
  · refine (List.sum_le_length_nsmul _ (ε⁻¹ ^ κ) fun y hy => ?_).trans_eq ?_
    · obtain ⟨c, -, rfl⟩ := List.mem_map.1 hy
      exact (h c).2
    · rw [List.length_map, nsmul_eq_mul]

end

end HierProposal

end SafeAgents

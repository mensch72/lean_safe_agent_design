import Trial.Power.CountAct
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Trial: step G6 on a model of one state, and the aim probability with several robots (wave 12)

* **A model with volumes on actions** (`ActModel`): one state with the actions `a` of the
  human, of volumes `vol a`, the successors `s` of masses `mass s` and counts `next s`, and the
  discounted aim probabilities `aim a s` of the goals "the action `a`, then the state `s`".
* **The count** (`actCount θ`): `1 + Σ_a Σ_s vol(a)^(1 − θζ) (mass(s)/p₀)^(1 − ζ) aim(a,s)^ζ
  next(s)`. The two readings of the split of an action stand side by side (ruling 112), by the
  share exponent `θ`: `actCount 1` (the copies are chosen by volume, the tie rule of ruling 64;
  exponent `1 − ζ`) and `actCount 0` (a copy can be aimed at; exponent 1). None is chosen.
* **Invariance** (`actCount_splitAct`): splitting an action into two copies of volumes
  `v₁ + v₂`, the copy `i` aimed at with `aim · (vᵢ/(v₁ + v₂))^θ`, leaves `actCount θ`, when
  the aim probabilities of the split action are positive.
* **Several robots** (`jointAim`): the aim probability under the profile of all AI players,
  the mean of the kernel over the product of the robots' mixed actions. It lies in `[0, 1]`
  (`jointAim_mem`) and is the kernel when the kernel ignores the robots (`jointAim_const`).

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

open Finset

/-- **A state with volumes on the human's actions** (step G6, a meaning for review): the goals
are the pairs "the action `a`, then the state `s`".

* `A`: the human's actions
* `S`: the successor states

The fields: `vol` the volumes of the actions, `mass` the masses of the states, `aim` the
discounted aim probability of each goal (with several robots, `jointAim` of the kernel times the
discount), `next` the counts of the successors. -/
structure ActModel (A S : Type) where
  /-- the volume of each action -/
  vol : A → ℝ
  /-- the mass of each successor -/
  mass : S → ℝ
  /-- the discounted aim probability of the goal "action, then state" -/
  aim : A → S → ℝ
  /-- the count of each successor -/
  next : S → ℝ

/-- **The count with weights on actions**, by the share exponent `θ` of the split of an action:
`1 + Σ_a Σ_s vol(a)^(1 − θζ) (mass(s)/p₀)^(1 − ζ) aim(a,s)^ζ next(s)`. At `θ = 1` the kernel is
`actKernel` up to the factor split of the weight; at `θ = 0` the volume enters linearly.

* `A`, `S`: the actions and the successors, finite
* `θ`: the share exponent
* `ζ`: the exponent
* `p₀`: the precision
* `M`: the model
* `[Fintype A]`, `[Fintype S]`: the actions and the states are finitely many

The result is a real. -/
noncomputable def actCount {A S : Type} [Fintype A] [Fintype S] (θ ζ p₀ : ℝ)
    (M : ActModel A S) : ℝ :=
  1 + ∑ a, ∑ s, M.vol a ^ (1 - θ * ζ) * (M.mass s / p₀) ^ (1 - ζ) * M.aim a s ^ ζ * M.next s

/-- **The split of an action on a model**: the action `none` of a model on `Option B` is split
into the copies `some none` (volume `v₁`) and `none` (volume `v₂`); the copy `i` is aimed at
with the probability of the action times `(vᵢ/(v₁ + v₂))^θ`. The other actions are unchanged.

* `B`: the other actions
* `S`: the successors
* `θ`: the share exponent
* `M`: the model
* `v₁`, `v₂`: the volumes of the copies

The result is a model on `Option (Option B)`. -/
noncomputable def splitAct {B S : Type} (θ : ℝ) (M : ActModel (Option B) S) (v₁ v₂ : ℝ) :
    ActModel (Option (Option B)) S where
  vol := fun
    | none => v₂
    | some none => v₁
    | some (some b) => M.vol (some b)
  mass := M.mass
  aim := fun
    | none => fun s => M.aim none s * (v₂ / (v₁ + v₂)) ^ θ
    | some none => fun s => M.aim none s * (v₁ / (v₁ + v₂)) ^ θ
    | some (some b) => M.aim (some b)
  next := M.next

/-- the contributions of the two copies of a split action add up to that of the action.

* `θ`, `ζ`: the exponents
* `v₁`, `v₂`, `q`: the volumes of the copies and the aim probability (implicit), positive by
  `h₁`, `h₂`, `hq`
* `h₁`, `h₂`, `hq`: the volumes `v₁`, `v₂` and the aim probability `q` are positive

The result is the equation. -/
theorem actSplit_term (θ ζ : ℝ) {v₁ v₂ q : ℝ} (h₁ : 0 < v₁) (h₂ : 0 < v₂) (hq : 0 < q) :
    v₂ ^ (1 - θ * ζ) * (q * (v₂ / (v₁ + v₂)) ^ θ) ^ ζ
      + v₁ ^ (1 - θ * ζ) * (q * (v₁ / (v₁ + v₂)) ^ θ) ^ ζ = (v₁ + v₂) ^ (1 - θ * ζ) * q ^ ζ := by
  have hs0 : 0 < v₁ + v₂ := add_pos h₁ h₂
  rw [copy_rpow θ ζ hq h₁ hs0, copy_rpow θ ζ hq h₂ hs0, Real.rpow_sub hs0, Real.rpow_sub h₁,
    Real.rpow_sub h₂]
  simp only [Real.rpow_one]
  have k0 := (Real.rpow_pos_of_pos hs0 (θ * ζ)).ne'
  have k1 := (Real.rpow_pos_of_pos h₁ (θ * ζ)).ne'
  have k2 := (Real.rpow_pos_of_pos h₂ (θ * ζ)).ne'
  field_simp
  ring

/-- **The count is invariant under the split of an action** (step G6, on a model): for every
share exponent `θ`, `actCount θ` of the split model is that of the model, when the copies have
positive volumes summing to the volume of the action and its aim probabilities are positive.

* `B`, `S`: the other actions and the successors, finite
* `θ`, `ζ`, `p₀`: the share exponent, the exponent and the precision
* `M`: the model
* `v₁`, `v₂`: the volumes of the copies (implicit), positive by `h₁`, `h₂`
* `hv`: `v₁ + v₂ = M.vol none`
* `hq`: the aim probabilities of the split action are positive
* `[Fintype B]`, `[Fintype S]`: the other actions and the states are finitely many
* `h₁`, `h₂`: the volumes `v₁` and `v₂` are positive

The result is the equation. -/
theorem actCount_splitAct {B S : Type} [Fintype B] [Fintype S] (θ ζ p₀ : ℝ)
    (M : ActModel (Option B) S) {v₁ v₂ : ℝ} (h₁ : 0 < v₁) (h₂ : 0 < v₂)
    (hv : v₁ + v₂ = M.vol none) (hq : ∀ s, 0 < M.aim none s) :
    actCount θ ζ p₀ (splitAct θ M v₁ v₂) = actCount θ ζ p₀ M := by
  simp only [actCount, Fintype.sum_option, splitAct]
  have key : ∑ s, v₂ ^ (1 - θ * ζ) * (M.mass s / p₀) ^ (1 - ζ)
        * (M.aim none s * (v₂ / (v₁ + v₂)) ^ θ) ^ ζ * M.next s
      + ∑ s, v₁ ^ (1 - θ * ζ) * (M.mass s / p₀) ^ (1 - ζ)
        * (M.aim none s * (v₁ / (v₁ + v₂)) ^ θ) ^ ζ * M.next s
      = ∑ s, M.vol none ^ (1 - θ * ζ) * (M.mass s / p₀) ^ (1 - ζ) * M.aim none s ^ ζ
        * M.next s := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    have := actSplit_term θ ζ h₁ h₂ (hq s)
    rw [← hv]
    linear_combination ((M.mass s / p₀) ^ (1 - ζ) * M.next s) * this
  linarith

/-- **The aim probability with several robots**: under the profile of all AI players, the mean
of the kernel `P` over the product of the robots' mixed actions,
`Σ_b (Π_i π_i(b_i)) P(b)`. `P b` is the probability, when the human aims at the goal, of
reaching it if the robots play the joint action `b`.

* `n`: the number of robots
* `B`: the actions of each robot, finite
* `π`: the mixed action of each robot
* `P`: the kernel, by the joint action of the robots
* `[(i : Fin n) → Fintype (B i)]`: every robot has finitely many actions

The result is a real. -/
noncomputable def jointAim {n : ℕ} {B : Fin n → Type} [∀ i, Fintype (B i)]
    (π : ∀ i, B i → ℝ) (P : (∀ i, B i) → ℝ) : ℝ :=
  ∑ b : ∀ i, B i, (∏ i, π i (b i)) * P b

/-- the product of the robots' mixed actions sums to 1.

* `n`, `B`: the robots and their actions
* `π`: the mixed actions (implicit)
* `hπ`: each sums to 1
* `[(i : Fin n) → Fintype (B i)]`: every robot has finitely many actions

The result is the equation. -/
theorem profile_sum_one {n : ℕ} {B : Fin n → Type} [∀ i, Fintype (B i)]
    {π : ∀ i, B i → ℝ} (hπ : ∀ i, ∑ j, π i j = 1) :
    ∑ b : ∀ i, B i, ∏ i, π i (b i) = 1 := by
  classical
  rw [← Fintype.prod_sum]
  simp [hπ]

/-- **Compatibility**: a kernel that ignores the robots gives its own value.

* `n`, `B`: the robots and their actions
* `π`: the mixed actions (implicit)
* `hπ`: each sums to 1
* `c`: the value of the kernel
* `[(i : Fin n) → Fintype (B i)]`: every robot has finitely many actions

The result is `jointAim π (fun _ => c) = c`. -/
theorem jointAim_const {n : ℕ} {B : Fin n → Type} [∀ i, Fintype (B i)]
    {π : ∀ i, B i → ℝ} (hπ : ∀ i, ∑ j, π i j = 1) (c : ℝ) :
    jointAim π (fun _ => c) = c := by
  rw [jointAim, ← Finset.sum_mul, profile_sum_one hπ, one_mul]

/-- **The joint aim probability is a probability**: for mixed actions (not negative, summing
to 1) and a kernel in `[0, 1]`.

* `n`, `B`: the robots and their actions
* `π`, `P`: the mixed actions and the kernel (implicit)
* `h0`: `π` is not negative
* `hπ`: each `π i` sums to 1
* `hP`: `0 ≤ P b ≤ 1`
* `[(i : Fin n) → Fintype (B i)]`: every robot has finitely many actions

The result is `0 ≤ jointAim π P ∧ jointAim π P ≤ 1`. -/
theorem jointAim_mem {n : ℕ} {B : Fin n → Type} [∀ i, Fintype (B i)]
    {π : ∀ i, B i → ℝ} {P : (∀ i, B i) → ℝ} (h0 : ∀ i j, 0 ≤ π i j)
    (hπ : ∀ i, ∑ j, π i j = 1) (hP : ∀ b, 0 ≤ P b ∧ P b ≤ 1) :
    0 ≤ jointAim π P ∧ jointAim π P ≤ 1 := by
  have hp : ∀ b : ∀ i, B i, 0 ≤ ∏ i, π i (b i) := fun b =>
    Finset.prod_nonneg fun i _ => h0 i (b i)
  refine ⟨Finset.sum_nonneg fun b _ => mul_nonneg (hp b) (hP b).1, ?_⟩
  rw [← profile_sum_one hπ]
  exact Finset.sum_le_sum fun b _ => mul_le_of_le_one_right (hp b) (hP b).2

end SafeAgents

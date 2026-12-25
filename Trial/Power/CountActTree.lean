import Trial.Power.CountActModel
import SafeAgents.Power.Axioms.CountTree

/-!
# Trial: step G6, the count with volumes on actions on a whole tree (wave 12)

* **Trees with volumes on actions** (`ActTreeN n`, depth at most `n`): a state is the list of
  the human's actions, each with its volume and the list of its successors, each with its mass,
  its discounted aim probability (the goal "the action, then the state") and its subtree.
* **The count** (`actTreeCount θ`), by recursion: `V(s) = 1 + Σ_a Σ_c vol(a)^(1 − θζ)
  (mass(c)/p₀)^(1 − ζ) aim(a,c)^ζ V(c)`. The two readings stand side by side (ruling 112):
  `θ = 1` (the tie rule of ruling 64) and `θ = 0` (a copy can be aimed at); none is chosen.
* **Invariance** (`actTreeCount_split`): splitting the first action of the root into two
  copies, the copy `i` aimed at with `aim · (vᵢ/(v₁ + v₂))^θ`, leaves `actTreeCount θ`.
* **Link to the library** (`actTreeCount_unit`): a state with one action of volume 1 and
  successors of mass `p₀` has the count of the rule N2 (`n2Rule`) at discount 1 on the pairs
  (aim probability, count of the successor): unit weights give the count without weights.

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

/-- **Trees with volumes on actions**, of depth at most `n` (a meaning for review): a leaf at
depth 0; otherwise the list of the actions `(volume, successors)`, each successor a triple
`(mass, discounted aim probability, subtree)`.

* the argument: the bound of the depth

The result is a type. -/
def ActTreeN : ℕ → Type
  | 0 => Unit
  | n + 1 => List (ℝ × List (ℝ × ℝ × ActTreeN n))

/-- a state from the list of its actions.

* `n`: the bound of the depth of the subtrees (implicit)
* `l`: the actions `(volume, successors)`

The result is a tree of depth at most `n + 1`. -/
def ActTreeN.mk {n : ℕ} (l : List (ℝ × List (ℝ × ℝ × ActTreeN n))) : ActTreeN (n + 1) := l

/-- **The count with weights on actions, on a tree**: `V = 1` at a leaf and
`V(s) = 1 + Σ_a Σ_c vol(a)^(1 − θζ) (mass(c)/p₀)^(1 − ζ) aim(a,c)^ζ V(c)`.

* `θ`: the share exponent of the split of an action
* `ζ`: the exponent
* `p₀`: the precision
* the two last arguments: the bound of the depth and the tree
* `n`: the bound of the depth

The result is a real. -/
noncomputable def actTreeCount (θ ζ p₀ : ℝ) : (n : ℕ) → ActTreeN n → ℝ
  | 0, _ => 1
  | n + 1, t => 1 + (List.map (fun a : ℝ × List (ℝ × ℝ × ActTreeN n) =>
      (a.2.map fun c => a.1 ^ (1 - θ * ζ) * (c.1 / p₀) ^ (1 - ζ) * c.2.1 ^ ζ
        * actTreeCount θ ζ p₀ n c.2.2).sum) t).sum

/-- the aim probabilities of the successors of an action, times `r^θ`.

* `n`: the bound of the depth (implicit)
* `θ`: the share exponent
* `r`: the share of the copy
* `cs`: the successors

The result is the list of the successors with the new aim probabilities. -/
noncomputable def scaleAim {n : ℕ} (θ r : ℝ) (cs : List (ℝ × ℝ × ActTreeN n)) :
    List (ℝ × ℝ × ActTreeN n) :=
  cs.map fun c => (c.1, c.2.1 * r ^ θ, c.2.2)

/-- the recursion of the count at a state.

* `θ`, `ζ`, `p₀`: as in `actTreeCount`
* `n`, `l`: the bound of the depth and the actions (implicit for `n`)

The result is the equation. -/
theorem actTreeCount_mk (θ ζ p₀ : ℝ) {n : ℕ} (l : List (ℝ × List (ℝ × ℝ × ActTreeN n))) :
    actTreeCount θ ζ p₀ (n + 1) (ActTreeN.mk l) = 1 + (l.map fun a =>
      (a.2.map fun c => a.1 ^ (1 - θ * ζ) * (c.1 / p₀) ^ (1 - ζ) * c.2.1 ^ ζ
        * actTreeCount θ ζ p₀ n c.2.2).sum).sum := rfl

/-- the contributions of the successors through the two copies add up to those through the
action.

* `θ`, `ζ`, `p₀`: as in `actTreeCount`
* `n`: the bound of the depth (implicit)
* `v₁`, `v₂`: the volumes of the copies (implicit), positive by `h₁`, `h₂`
* `cs`: the successors
* `hq`: their aim probabilities are positive
* `h₁`, `h₂`: the volumes `v₁` and `v₂` are positive

The result is the equation. -/
theorem scaleAim_sum (θ ζ p₀ : ℝ) {n : ℕ} {v₁ v₂ : ℝ} (h₁ : 0 < v₁) (h₂ : 0 < v₂)
    (cs : List (ℝ × ℝ × ActTreeN n)) (hq : ∀ c ∈ cs, 0 < c.2.1) :
    ((scaleAim θ (v₁ / (v₁ + v₂)) cs).map fun c => v₁ ^ (1 - θ * ζ) * (c.1 / p₀) ^ (1 - ζ)
        * c.2.1 ^ ζ * actTreeCount θ ζ p₀ n c.2.2).sum
      + ((scaleAim θ (v₂ / (v₁ + v₂)) cs).map fun c => v₂ ^ (1 - θ * ζ) * (c.1 / p₀) ^ (1 - ζ)
        * c.2.1 ^ ζ * actTreeCount θ ζ p₀ n c.2.2).sum
      = (cs.map fun c => (v₁ + v₂) ^ (1 - θ * ζ) * (c.1 / p₀) ^ (1 - ζ) * c.2.1 ^ ζ
        * actTreeCount θ ζ p₀ n c.2.2).sum := by
  induction cs with
  | nil => simp [scaleAim]
  | cons c cs ih =>
    have ih' := ih fun d hd => hq d (List.mem_cons_of_mem c hd)
    have := actSplit_term θ ζ h₁ h₂ (hq c List.mem_cons_self)
    simp only [scaleAim, List.map_cons, List.sum_cons] at ih' ⊢
    linear_combination ih' + ((c.1 / p₀) ^ (1 - ζ) * actTreeCount θ ζ p₀ n c.2.2) * this

/-- **The count on a tree is invariant under the split of an action** (step G6): for every
share exponent `θ`, splitting the first action of the root, of volume `v₁ + v₂`, into copies
of volumes `v₁`, `v₂` aimed at with `aim · (vᵢ/(v₁ + v₂))^θ` leaves `actTreeCount θ`.

* `θ`, `ζ`, `p₀`: as in `actTreeCount`
* `n`: the bound of the depth (implicit)
* `v₁`, `v₂`: the volumes of the copies (implicit), positive by `h₁`, `h₂`
* `cs`: the successors of the action
* `rest`: the other actions
* `hq`: the aim probabilities of the action are positive
* `h₁`, `h₂`: the volumes `v₁` and `v₂` are positive

The result is the equation. -/
theorem actTreeCount_split (θ ζ p₀ : ℝ) {n : ℕ} {v₁ v₂ : ℝ} (h₁ : 0 < v₁) (h₂ : 0 < v₂)
    (cs : List (ℝ × ℝ × ActTreeN n)) (rest : List (ℝ × List (ℝ × ℝ × ActTreeN n)))
    (hq : ∀ c ∈ cs, 0 < c.2.1) :
    actTreeCount θ ζ p₀ (n + 1) (ActTreeN.mk ((v₁, scaleAim θ (v₁ / (v₁ + v₂)) cs)
        :: (v₂, scaleAim θ (v₂ / (v₁ + v₂)) cs) :: rest))
      = actTreeCount θ ζ p₀ (n + 1) (ActTreeN.mk ((v₁ + v₂, cs) :: rest)) := by
  simp only [actTreeCount_mk, List.map_cons, List.sum_cons]
  have := scaleAim_sum θ ζ p₀ h₁ h₂ cs hq
  linarith

/-- **Unit weights give the rule N2** (the link to the library): a state with one action of
volume 1 whose successors have the mass `p₀ ≠ 0` has the count `n2Rule 1 ζ` of the pairs
(discounted aim probability, count of the successor), for both readings `θ`.

* `θ`, `ζ`, `p₀`: as in `actTreeCount`
* `n`: the bound of the depth (implicit)
* `hp`: `p₀ ≠ 0`
* `cs`: the successors of the action
* `hm`: their masses are `p₀`

The result is the equation. -/
theorem actTreeCount_unit (θ ζ : ℝ) {p₀ : ℝ} {n : ℕ} (hp : p₀ ≠ 0)
    (cs : List (ℝ × ℝ × ActTreeN n)) (hm : ∀ c ∈ cs, c.1 = p₀) :
    actTreeCount θ ζ p₀ (n + 1) (ActTreeN.mk [(1, cs)])
      = n2Rule 1 ζ ((cs.map fun c => (c.2.1, actTreeCount θ ζ p₀ n c.2.2) : List (ℝ × ℝ))) := by
  simp only [actTreeCount_mk, n2Rule, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, Multiset.map_coe, Multiset.sum_coe, List.map_map, Real.one_rpow, one_mul]
  congr 2
  refine List.map_congr_left fun c hc => ?_
  simp [hm c hc, div_self hp]

end SafeAgents

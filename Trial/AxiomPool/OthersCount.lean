import Trial.AxiomPool.OthersPlay
import SafeAgents.Power.CompoundLevels

/-!
# New options of the others: the count with volumes and discounting

In each move a person and the others choose at the same time (`Contest` in `OthersPlay.lean`). The
sure chance of a path of the play is the greatest chance that some plan of the person makes sure of,
whatever the others do. `Contest.total` adds up a power of the sure chance of each path. Here each
path has a weight in addition. It can stand for the volume of the path and for its discounting.

* `count`: the sum over all paths, each with its weight and a power of its sure chance. The weight
  may depend on the list of all outcomes on the path.
* `count_move`: this sum is found move by move, as in the published note.
* **`count_fewer`: if the others have fewer options in some moves, the count does not fall.** So
  with sure chances no new option of another person or of the robot raises the power of a person.
* **`everybody_fewer`: the same holds for the power of all persons together.** Here each person has
  a play of its own, and all others, the robot among them, are on the other side.
-/

namespace SafeAgents.Others
open Finset
variable {Ω : Type}
namespace Contest

/-- The outcomes on a path of a play, in their order, as a list of numbers. The path that stops at
once has the empty list.

* `Ω`: the ends of the play (implicit)
* `T`: the play

The result: a list for each path. -/
def steps : (T : Contest Ω) → T.Way → List ℕ
  | done _, _ => []
  | move _ _, none => []
  | move _ next, some ⟨c, w⟩ => (c : ℕ) :: steps (next c) w

/-- **The sum over all paths of the play**, each with a weight and a power of its sure chance. The
weight can stand for the volume of the path and for its discounting.

* `Ω`: the ends of the play (implicit)
* `ζ`: the exponent for sure chances
* `v`: the weight of a path, from the list of the outcomes on it
* `T`: the play

The result is a number. -/
noncomputable def count (ζ : ℝ) (v : List ℕ → ℝ) (T : Contest Ω) : ℝ :=
  ∑ w : T.Way, v (T.steps w) * T.sureAlong w ^ ζ

/-- If the play is over, the count is the weight of the path that stops at once.

* `Ω`: the ends of the play (implicit)
* `ζ`: the exponent for sure chances
* `v`: the weight of a path, from the list of the outcomes on it
* `ω`: the end

The result is the equation. -/
theorem count_done (ζ : ℝ) (v : List ℕ → ℝ) (ω : Ω) : (done ω).count ζ v = v [] := by
  change ∑ w : Unit, v [] * (1 : ℝ) ^ ζ = v []
  simp

/-- **The count, move by move**: the weight of the path that stops at once, plus, for each outcome,
a power of its sure chance times the count from there on. There, each path has the weight of the
whole path.

* `Ω`: the ends of the play (implicit)
* `n`: the person has `n + 1` options (implicit)
* `k`: the others have `k + 1` options (implicit)
* `m`: there are `m + 1` outcomes (implicit)
* `ζ`: the exponent for sure chances
* `v`: the weight of a path, from the list of the outcomes on it
* `p`: the chance of each outcome, for each option of the person and each option of the others
* `next`: the play that follows after each outcome
* `h`: no chance is negative

The result is the equation. -/
theorem count_move {n k m : ℕ} (ζ : ℝ) (v : List ℕ → ℝ)
    (p : Fin (n + 1) → Fin (k + 1) → Fin (m + 1) → ℝ) (next : Fin (m + 1) → Contest Ω)
    (h : (move p next).Nonneg) : (move p next).count ζ v =
      v [] + ∑ c, sureHidden (fun i j => p i j c) ^ ζ *
        (next c).count ζ fun l => v ((c : ℕ) :: l) := by
  change ∑ w : Option ((c : Fin (m + 1)) × Way (next c)),
    v ((move p next).steps w) * (move p next).sureAlong w ^ ζ = _
  rw [Fintype.sum_option]
  congr 1
  · change v [] * (1 : ℝ) ^ ζ = v []
    rw [Real.one_rpow, mul_one]
  · rw [Fintype.sum_sigma]
    refine sum_congr rfl fun c _ => ?_
    rw [count, mul_sum]
    refine sum_congr rfl fun w _ => ?_
    change v ((c : ℕ) :: (next c).steps w) *
      (sureHidden (fun i j => p i j c) * (next c).sureAlong w) ^ ζ = _
    rw [Real.mul_rpow (sureHidden_nonneg fun i j => h.1 i j c) (sureAlong_nonneg _ (h.2 c) w)]
    ring

/-- A common factor of all weights is a factor of the count. With it `count_move` takes the form of
the published note, if the weight of a path is the product of the weights of its moves.

* `Ω`: the ends of the play (implicit)
* `ζ`: the exponent for sure chances
* `a`: the common factor
* `v`: the weight of a path, from the list of the outcomes on it
* `T`: the play

The result is the equation. -/
theorem count_mul (ζ a : ℝ) (v : List ℕ → ℝ) (T : Contest Ω) :
    (T.count ζ fun l => a * v l) = a * T.count ζ v := by
  simp only [count, mul_sum, mul_assoc]

/-- The count is not negative.

* `Ω`: the ends of the play (implicit)
* `ζ`: the exponent for sure chances
* `v`, `hv`: the weight of a path, from the list of the outcomes on it; never negative
* `T`, `hT`: a play without negative chances

The result is the inequality. -/
theorem count_nonneg (ζ : ℝ) {v : List ℕ → ℝ} (hv : ∀ l, 0 ≤ v l) {T : Contest Ω}
    (hT : T.Nonneg) : 0 ≤ T.count ζ v :=
  sum_nonneg fun w _ => mul_nonneg (hv _) (Real.rpow_nonneg (sureAlong_nonneg T hT w) ζ)

/-- **If the others have fewer options, the count does not fall**, whatever the weights of the paths
are.

* `Ω`: the ends of the play (implicit)
* `ζ`, `hζ`: the exponent for sure chances; not negative
* `T'`: the play in which the others have fewer options (implicit)
* `T`: the play with all options of the others (implicit)
* `h`: the first play arises from the second one if the others lose some options
* `v`: the weight of a path, from the list of the outcomes on it (implicit)

The result: if no weight and no chance is negative, the inequality. -/
theorem count_fewer {ζ : ℝ} (hζ : 0 ≤ ζ) {T' T : Contest Ω} (h : Fewer T' T) :
    ∀ {v : List ℕ → ℝ}, (∀ l, 0 ≤ v l) → T.Nonneg → T.count ζ v ≤ T'.count ζ v := by
  induction h with
  | done ω => exact fun _ _ => le_rfl
  | move p j next' next h ih =>
    intro v hv g
    rw [count_move ζ v p next g, count_move ζ v _ next' ((Fewer.move p j next' next h).nonneg g)]
    refine add_le_add le_rfl (sum_le_sum fun c _ => ?_)
    refine mul_le_mul (Real.rpow_le_rpow (sureHidden_nonneg fun a b => g.1 a b c) ?_ hζ)
      (ih c (fun l => hv _) (g.2 c)) (count_nonneg ζ (fun l => hv _) (g.2 c))
        (Real.rpow_nonneg (sureHidden_nonneg fun a b => g.1 a (j b) c) ζ)
    obtain ⟨⟨x, hx, h1⟩, _⟩ := sureHidden_spec fun a b => p a b c
    exact le_sureHidden hx fun b => h1 (j b)

/-- The count is at least the weight of the path that stops at once.

* `Ω`: the ends of the play (implicit)
* `ζ`: the exponent for sure chances
* `v`, `hv`: the weight of a path, from the list of the outcomes on it; never negative
* `T`: the play (implicit)

The result: if no chance is negative, the inequality. -/
theorem start_le_count (ζ : ℝ) {v : List ℕ → ℝ} (hv : ∀ l, 0 ≤ v l) :
    ∀ {T : Contest Ω}, T.Nonneg → v [] ≤ T.count ζ v
  | done ω, _ => (count_done ζ v ω).ge
  | move p next, h => by
    rw [count_move ζ v p next h]
    exact le_add_of_nonneg_right (sum_nonneg fun c _ => mul_nonneg
      (Real.rpow_nonneg (sureHidden_nonneg fun i j => h.1 i j c) ζ)
      (count_nonneg ζ (fun l => hv _) (h.2 c)))

/-- **With sure chances a new option of the robot never raises the power of all persons together.**
Each person has a play of its own; all others, the robot among them, are on the other side. If they
have fewer options, the power of all does not fall.

* `Ω`: the ends of the play (implicit)
* `H`, `[Fintype H]`, `[Nonempty H]`: the persons, finitely many and at least one
* `ζ`, `hζ`: the exponent for sure chances; positive
* `ξ`, `hξ`: the exponent for inequality; positive
* `ω`, `hω`: the weight of each person; positive
* `v`, `hv`: for each person, the weight of a path, from the list of the outcomes on it; never
  negative
* `h1`: the path that stops at once has a positive weight
* `T'`: for each person, the play in which the others have fewer options (implicit)
* `T`, `hT`: for each person, the play with all options of the others; no chance is negative
* `hF`: for each person, the first play arises from the second one if the others lose some options

The result is the inequality. -/
theorem everybody_fewer {H : Type} [Fintype H] [Nonempty H] {ζ ξ : ℝ} (hζ : 0 < ζ) (hξ : 0 < ξ)
    {ω : H → ℝ} (hω : ∀ h, 0 < ω h) {v : H → List ℕ → ℝ} (hv : ∀ h l, 0 ≤ v h l)
    (h1 : ∀ h, 0 < v h []) {T' T : H → Contest Ω} (hT : ∀ h, (T h).Nonneg)
    (hF : ∀ h, Fewer (T' h) (T h)) :
    levelP ξ ω (fun h => levelI ζ ((T h).count ζ (v h))) ≤
      levelP ξ ω fun h => levelI ζ ((T' h).count ζ (v h)) := by
  have hI : ∀ h, levelI ζ ((T h).count ζ (v h)) ≤ levelI ζ ((T' h).count ζ (v h)) := fun h =>
    mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le one_lt_two
      ((h1 h).trans_le (start_le_count ζ (hv h) (hT h))) (count_fewer hζ.le (hF h) (hv h) (hT h)))
      (one_div_pos.2 hζ).le
  refine mul_le_mul_of_nonpos_left (Real.logb_le_logb_of_le one_lt_two
    (sum_pos (fun h _ => mul_pos (hω h) (Real.rpow_pos_of_pos two_pos _)) univ_nonempty)
    (sum_le_sum fun h _ => mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) (hω h).le))
    (neg_nonpos.2 (one_div_pos.2 hξ).le)
  exact neg_le_neg (mul_le_mul_of_nonneg_left (hI h) hξ.le)

end Contest
end SafeAgents.Others

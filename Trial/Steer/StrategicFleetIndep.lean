import SafeAgents.Steer.StrategicWeight

/-!
# The six axioms of the fleet aggregate F are independent (plan task 4.5, part (A))

`fleetSumForm_iff` (`SafeAgents/Steer/StrategicFleetSuff.lean`) characterises the fleet aggregate F,
up to a positive factor, by six axioms on the functionals of lists of arbitrary reals: (sP1a)
anonymity, strict monotonicity, (sP3a) independence, (sP4b) weakest-link focus, (sP5n) delay
invariance and (sP8) additivity for a single robot.  Here each of them is shown not to follow from
the other five: for each there is a functional that violates it and satisfies the other five
(`sixAxioms_independent`), and also the axioms of the note that are not among the six, in the
strongest readings that the functional allows (the theorems `indep_…`):

| axiom violated | functional | besides the other five it satisfies |
|---|---|---|
| (sP1a) | `fleetW 1 w` with `w = 1, 2, 2, …` | continuity, (sP5e), (sP7a) |
| monotonicity | the constant 0 | continuity, (sP5e), (sP7a) |
| (sP3a) | the average of `fleet 1` and `fleet 2` | continuity, (sP5e), (sP6a), (sP7a) |
| (sP4b) | `fleetMean 1` | (sP1b), continuity, (sP5e), (sP6a), (sP7a) |
| (sP5n) | `h⁻¹(∑_r h(v_r))`, `h v = 2^(−v) + 2^(−2v)` | continuity, (sP6a), (sP7a) |
| (sP8) | `fleet 1 + 1` | continuity, (sP5e), (sP6a), (sP7a) |

In the first line (sP6a) is not in the list, and it cannot be: a weighted aggregate satisfies it
only with equal weights (`axiomSP6a_weight_iff`).
-/

namespace SafeAgents

namespace Steerability

open Set

/-! ### The list of the six axioms -/

/-- **the six axioms of `fleetSumForm_iff`**, on lists of arbitrary reals, numbered 0 to 5:
(sP1a), strict monotonicity, (sP3a), (sP4b), (sP5n), (sP8).

* `Φ`: the fleet functional

The result is the list of the six propositions, a function of the number of the axiom. -/
def sixAxioms (Φ : List ℝ → ℝ) : Fin 6 → Prop :=
  ![AxiomSP1a univ Φ, SPIncreasing univ Φ, AxiomSP3a univ Φ, AxiomSP4b univ Φ, AxiomSP5n univ Φ,
    AxiomSP8 univ Φ]

/-! ### Without anonymity: unequal weights -/

/-- the weights 1, 2, 2, … of the model that violates (sP1a).

* `i`: the robot

The result is 1 for robot 0 and 2 for every other robot. -/
def weightOneTwo (i : ℕ) : ℝ := if i = 0 then 1 else 2

/-- the weights 1, 2, 2, … are positive.

* `i`: the robot

The result is `0 < weightOneTwo i`. -/
theorem weightOneTwo_pos (i : ℕ) : 0 < weightOneTwo i := by
  unfold weightOneTwo; split_ifs <;> norm_num

/-- **(sP1a) does not follow**: `−log₂(2^(−v_0) + 2 ∑_{i>0} 2^(−v_i))` satisfies (sP2a), (sP3a),
(sP4b), (sP5e), (sP7a) and (sP8), but neither (sP1a) nor (sP6a).

The result is the conjunction of these statements. -/
theorem indep_sP1a : ¬ AxiomSP1a univ (fleetW 1 weightOneTwo) ∧
    AxiomSP2a univ (fleetW 1 weightOneTwo) ∧ AxiomSP3a univ (fleetW 1 weightOneTwo) ∧
    AxiomSP4b univ (fleetW 1 weightOneTwo) ∧ AxiomSP5e univ (fleetW 1 weightOneTwo) ∧
    AxiomSP7a univ (fleetW 1 weightOneTwo) ∧ AxiomSP8 univ (fleetW 1 weightOneTwo) ∧
    ¬ AxiomSP6a univ (fleetW 1 weightOneTwo) := by
  have h : ∀ l : List ℝ, l ≠ [] → fleetW 1 weightOneTwo l = 1 * fleetW 1 weightOneTwo l :=
    fun l _ => (one_mul _).symm
  have hne : ¬ ∀ i j, weightOneTwo i = weightOneTwo j := fun H => by
    have := H 0 1
    simp [weightOneTwo] at this
  obtain ⟨h2, h3, h4, h5, -⟩ := axioms_of_fleetWeightForm (D := univ)
    ⟨1, 1, weightOneTwo, one_pos, one_pos, weightOneTwo_pos, fun l hl _ => h l hl⟩
  refine ⟨fun h1 => hne ((axiomSP1a_weight_iff one_pos one_pos weightOneTwo_pos h).1 h1), h2, h3,
    h4, h5, (axiomSP7a_weight_iff one_pos one_pos weightOneTwo_pos h).2 ⟨2, fun i j => ?_⟩,
    (axiomSP8_weight_iff one_pos one_pos weightOneTwo_pos h).2 (by simp [weightOneTwo]),
    fun h6 => hne ((axiomSP6a_weight_iff one_pos one_pos weightOneTwo_pos h).1 h6)⟩
  unfold weightOneTwo
  split_ifs <;> norm_num

/-! ### Without monotonicity: a constant -/

/-- **Strict monotonicity does not follow**: the constant functional 0 satisfies (sP1b),
continuity, (sP3a), (sP4b), (sP5e), (sP7a) and (sP8), but it is not strictly increasing.

The result is the conjunction of these statements. -/
theorem indep_increasing : ¬ SPIncreasing univ (fun _ => 0) ∧
    AxiomSP1b univ (fun _ => 0) ∧ SPContinuous univ (fun _ => 0) ∧ AxiomSP3a univ (fun _ => 0) ∧
    AxiomSP4b univ (fun _ => 0) ∧ AxiomSP5e univ (fun _ => 0) ∧ AxiomSP7a univ (fun _ => 0) ∧
    AxiomSP8 univ (fun _ => 0) := by
  refine ⟨fun h => ?_, fun _ _ _ _ _ _ _ => rfl, fun _ _ ε hε => ⟨1, one_pos, fun _ _ _ => ?_⟩,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => Iff.rfl, fun _ _ _ ε hε => ⟨0, fun _ _ _ => ?_⟩,
    fun _ _ _ _ _ _ _ _ _ _ h => h, ⟨0, mem_univ _, 1, mem_univ _, one_pos,
      fun _ _ _ _ _ _ _ _ _ _ _ _ => lt_irrefl _⟩, fun _ _ _ _ _ => (add_zero _).symm⟩
  · exact lt_irrefl _ (h [] [] 0 1 (valuesIn_univ _) (valuesIn_univ _) (mem_univ _) (mem_univ _)
      one_pos)
  · rwa [sub_self, abs_zero]
  · rwa [sub_self, abs_zero]

/-! ### Without independence: the average of two aggregates -/

/-- a transfer from `x₂` to `x₁` that no gain of the other robot makes up, with the two values
named, for a separable functional with positive terms.

* `D`, `S`: the set of values, and a set that contains the sums (implicit)
* `Φ`, `G`, `φ`: as in `SepForm` (implicit)
* `x₁`, `x₂`: the two values (implicit)
* `h`: `Φ` is separable
* `hS`: the sums lie in `S`
* `hG`: every `G_n`, `n > 0`, is strictly decreasing on `S`
* `h₁`: `x₁ ∈ D`
* `hφ`: one term at `x₁` outweighs two terms at `x₂`
* `hφ0`: the terms are not negative
* `x₃`: the new value of the other robot
* `h₃`: `x₃ ∈ D`
* `l`: the values before
* `hl`: they lie in `D`
* `i`, `j`: the two robots
* `hi`, `hj`, `hij`: they are two different places of `l`
* `hgi`, `hgj`: both have the value `x₂` before

The result is `Φ ((l.set i x₁).set j x₃) ≤ Φ l`. -/
theorem SepForm.le_of_loss {D S : Set ℝ} {Φ : List ℝ → ℝ} {G : ℕ → ℝ → ℝ} {φ : ℕ → ℝ → ℝ}
    {x₁ x₂ : ℝ} (h : SepForm D Φ G φ)
    (hS : ∀ l : List ℝ, l ≠ [] → ValuesIn D l → (l.mapIdx φ).sum ∈ S)
    (hG : ∀ n, 0 < n → StrictAntiOn (G n) S) (h₁ : x₁ ∈ D)
    (hφ : ∀ i j : ℕ, φ i x₂ + φ j x₂ ≤ φ i x₁) (hφ0 : ∀ i, ∀ x ∈ D, 0 ≤ φ i x) (x₃ : ℝ)
    (h₃ : x₃ ∈ D) (l : List ℝ) (hl : ValuesIn D l) (i j : ℕ) (hi : i < l.length)
    (hj : j < l.length) (hij : i ≠ j) (hgi : l.getD i 0 = x₂) (hgj : l.getD j 0 = x₂) :
    Φ ((l.set i x₁).set j x₃) ≤ Φ l := by
  have hne : l ≠ [] := by rintro rfl; simp at hi
  have hne' : (l.set i x₁).set j x₃ ≠ [] := by simpa using hne
  have hl' : ValuesIn D ((l.set i x₁).set j x₃) := by
    intro z hz
    rcases List.mem_or_eq_of_mem_set hz with hz | rfl
    · rcases List.mem_or_eq_of_mem_set hz with hz | rfl
      · exact hl z hz
      · exact h₁
    · exact h₃
  have hlen : ((l.set i x₁).set j x₃).length = l.length := by simp
  rw [h _ hne' hl', h l hne hl, hlen]
  refine (hG _ (List.length_pos_iff.2 hne)).antitoneOn (hS l hne hl) (hS _ hne' hl') ?_
  rw [sum_mapIdx_set_set φ x₁ x₃ l i j hi hj hij, hgi, hgj]
  linarith [hφ i j, hφ0 j x₃ h₃]

/-- the average of `fleet 1` and `fleet 2` (the model that violates (sP3a)).

* `l`: the list of the robots' values

The result is `(fleet 1 l + fleet 2 l) / 2`. -/
noncomputable def fleetAvg (l : List ℝ) : ℝ := (fleet 1 l + fleet 2 l) / 2

/-- the values of the average on two fleets of four robots, written as one logarithm.

* `A`, `B`: the sums of `2^(−v)` and of `2^(−2v)` over the fleet (implicit)
* `l`: the fleet (implicit)
* `hA`, `hB`: the sums are positive
* `h₁`, `h₂`: they are the sums of `l`

The result is `fleetAvg l = −(1/4) log₂ (A² B)`. -/
theorem fleetAvg_eq {A B : ℝ} {l : List ℝ} (hA : 0 < A) (hB : 0 < B)
    (h₁ : (l.map fun v => (2 : ℝ) ^ (-(1 : ℝ) * v)).sum = A)
    (h₂ : (l.map fun v => (2 : ℝ) ^ (-(2 : ℝ) * v)).sum = B) :
    fleetAvg l = -(1 / 4) * Real.logb 2 (A ^ 2 * B) := by
  rw [fleetAvg, fleet, fleet, h₁, h₂, Real.logb_mul (pow_pos hA 2).ne' hB.ne', Real.logb_pow]
  push_cast
  ring

/-- **(sP3a) does not follow**: the average of `fleet 1` and `fleet 2` satisfies (sP1a), (sP2a),
(sP4b), (sP5e), (sP6a), (sP7a) and (sP8), but not (sP3a).  The order of the fleets
`(z, −3, 1, 1)` and `(z, −2, −2, −1)` depends on `z`: the first is less steerable for `z = 0`, the
second for `z = −5`.

The result is the conjunction of these statements. -/
theorem indep_sP3a : ¬ AxiomSP3a univ fleetAvg ∧ AxiomSP1a univ fleetAvg ∧
    AxiomSP2a univ fleetAvg ∧ AxiomSP4b univ fleetAvg ∧ AxiomSP5e univ fleetAvg ∧
    AxiomSP6a univ fleetAvg ∧ AxiomSP7a univ fleetAvg ∧ AxiomSP8 univ fleetAvg := by
  have hF : ∀ ξ : ℝ, 0 < ξ → FleetSumForm univ (fleet ξ) := fun ξ hξ =>
    ⟨1, ξ, one_pos, hξ, fun l _ _ => (one_mul _).symm⟩
  obtain ⟨a1, a2, -, a4, -, a6, a8⟩ := axioms_of_fleetSumForm (hF 1 one_pos)
  obtain ⟨b1, b2, -, b4, -, b6, b8⟩ := axioms_of_fleetSumForm (hF 2 two_pos)
  have hloss : ∀ ξ : ℝ, 1 ≤ ξ → ∀ (x₃ : ℝ) (l : List ℝ) (i j : ℕ), i < l.length → j < l.length →
      i ≠ j → l.getD i 0 = 1 → l.getD j 0 = 1 → fleet ξ ((l.set i 0).set j x₃) ≤ fleet ξ l := by
    intro ξ hξ x₃ l i j hi hj hij hgi hgj
    have hξ0 : 0 < ξ := lt_of_lt_of_le one_pos hξ
    have hsep : SepForm univ (fleet ξ) (fun _ t => -(1 / ξ) * Real.logb 2 t)
        (fun _ v => (2 : ℝ) ^ (-ξ * v)) := fun l _ _ => by rw [fleet, mapIdx_const]
    refine hsep.le_of_loss (S := Ioi 0) (fun l hne _ => ?_) (fun n _ s hs t _ hst => ?_)
      (mem_univ _) (fun _ _ => ?_) (fun _ x _ => (Real.rpow_pos_of_pos two_pos _).le) x₃
      (mem_univ _) l (valuesIn_univ _) i j hi hj hij hgi hgj
    · rw [mapIdx_const]
      simpa only [neg_mul, mem_Ioi] using sum_exp_pos ξ hne
    · exact mul_lt_mul_of_neg_left (Real.logb_lt_logb one_lt_two (mem_Ioi.1 hs) hst)
        (neg_neg_of_pos (one_div_pos.2 hξ0))
    · have e : (2 : ℝ) ^ (-ξ * 1) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      rw [Real.rpow_neg_one] at e
      rw [mul_zero, Real.rpow_zero]
      linarith
  refine ⟨fun h3 => ?_, fun l l' hl hp => ?_, ⟨fun l₁ l₂ x y h₁ h₂ hx hy hxy => ?_,
    fun l hl ε hε => ?_⟩, fun l hne hl ε hε => ?_, sP5e_of_shift (κ := 1) fun l hne _ d _ => ?_,
    fun l l' hl hl' ht => ?_, ⟨0, mem_univ _, 1, mem_univ _, one_pos,
      fun x₃ _ _ l i j _ hi hj hij hgi hgj => ?_⟩, fun x _ y _ _ => ?_⟩
  · have key := h3 [] [-3, 1, 1] [] [-2, -2, -1] 0 (-5) rfl rfl (valuesIn_univ _)
      (valuesIn_univ _) (valuesIn_univ _) (valuesIn_univ _) (mem_univ _) (mem_univ _)
    simp only [List.nil_append] at key
    have p : ∀ (n : ℕ) (x : ℝ), x = n → (2 : ℝ) ^ x = 2 ^ n := fun n x hx => by
      rw [hx, Real.rpow_natCast]
    have q : ∀ (n : ℕ) (x : ℝ), x = -n → (2 : ℝ) ^ x = (2 ^ n)⁻¹ := fun n x hx => by
      rw [hx, Real.rpow_neg two_pos.le, Real.rpow_natCast]
    have e₁ : fleetAvg [0, -3, 1, 1] = -(1 / 4) * Real.logb 2 (10 ^ 2 * (131 / 2)) := by
      refine fleetAvg_eq (by norm_num) (by norm_num) ?_ ?_ <;>
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      · rw [p 0 _ (by norm_num), p 3 _ (by norm_num), q 1 _ (by norm_num)]; norm_num
      · rw [p 0 _ (by norm_num), p 6 _ (by norm_num), q 2 _ (by norm_num)]; norm_num
    have e₂ : fleetAvg [0, -2, -2, -1] = -(1 / 4) * Real.logb 2 (11 ^ 2 * 37) := by
      refine fleetAvg_eq (by norm_num) (by norm_num) ?_ ?_ <;>
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      · rw [p 0 _ (by norm_num), p 2 _ (by norm_num), p 1 _ (by norm_num)]; norm_num
      · rw [p 0 _ (by norm_num), p 4 _ (by norm_num), p 2 _ (by norm_num)]; norm_num
    have e₃ : fleetAvg [-5, -3, 1, 1] = -(1 / 4) * Real.logb 2 (41 ^ 2 * (2177 / 2)) := by
      refine fleetAvg_eq (by norm_num) (by norm_num) ?_ ?_ <;>
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      · rw [p 5 _ (by norm_num), p 3 _ (by norm_num), q 1 _ (by norm_num)]; norm_num
      · rw [p 10 _ (by norm_num), p 6 _ (by norm_num), q 2 _ (by norm_num)]; norm_num
    have e₄ : fleetAvg [-5, -2, -2, -1] = -(1 / 4) * Real.logb 2 (42 ^ 2 * 1060) := by
      refine fleetAvg_eq (by norm_num) (by norm_num) ?_ ?_ <;>
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      · rw [p 5 _ (by norm_num), p 2 _ (by norm_num), p 1 _ (by norm_num)]; norm_num
      · rw [p 10 _ (by norm_num), p 4 _ (by norm_num), p 2 _ (by norm_num)]; norm_num
    rw [e₁, e₂, e₃, e₄, mul_lt_mul_left_of_neg (by norm_num), mul_lt_mul_left_of_neg (by norm_num),
      Real.logb_lt_logb_iff one_lt_two (by norm_num) (by norm_num),
      Real.logb_lt_logb_iff one_lt_two (by norm_num) (by norm_num)] at key
    norm_num at key
  · rw [fleetAvg, fleetAvg, a1 l l' hl hp, b1 l l' hl hp]
  · have := a2.1 l₁ l₂ x y h₁ h₂ hx hy hxy
    have := b2.1 l₁ l₂ x y h₁ h₂ hx hy hxy
    unfold fleetAvg
    linarith
  · obtain ⟨δ₁, hδ₁, H₁⟩ := a2.2 l hl ε hε
    obtain ⟨δ₂, hδ₂, H₂⟩ := b2.2 l hl ε hε
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun l' hl' hn => ?_⟩
    have h₁ := abs_lt.1 (H₁ l' hl' (hn.imp fun x y h => h.trans_le (min_le_left _ _)))
    have h₂ := abs_lt.1 (H₂ l' hl' (hn.imp fun x y h => h.trans_le (min_le_right _ _)))
    unfold fleetAvg
    exact abs_lt.2 ⟨by linarith [h₁.1, h₂.1], by linarith [h₁.2, h₂.2]⟩
  · obtain ⟨B₁, H₁⟩ := a4 l hne hl ε hε
    obtain ⟨B₂, H₂⟩ := b4 l hne hl ε hε
    refine ⟨max B₁ B₂, fun x hx hB => ?_⟩
    have h₁ := abs_lt.1 (H₁ x hx ((le_max_left _ _).trans_lt hB))
    have h₂ := abs_lt.1 (H₂ x hx ((le_max_right _ _).trans_lt hB))
    unfold fleetAvg
    exact abs_lt.2 ⟨by linarith [h₁.1, h₂.1], by linarith [h₁.2, h₂.2]⟩
  · have e : ∀ ξ : ℝ, ξ ≠ 0 → fleet ξ (l.map (· + d)) = fleet ξ l + d := fun ξ hξ => by
      rw [← fleetW_one, ← fleetW_one, fleetW_shift hξ (fun _ => one_pos) hne]
    rw [fleetAvg, fleetAvg, e 1 one_ne_zero, e 2 two_ne_zero]
    ring
  · have := a6 l l' hl hl' ht
    have := b6 l l' hl hl' ht
    unfold fleetAvg
    linarith
  · have := hloss 1 le_rfl x₃ l i j hi hj hij hgi hgj
    have := hloss 2 one_le_two x₃ l i j hi hj hij hgi hgj
    unfold fleetAvg
    exact not_lt.2 (by linarith)
  · rw [fleetAvg, fleetAvg, fleetAvg, a8 x (mem_univ _) y (mem_univ _) (mem_univ _),
      b8 x (mem_univ _) y (mem_univ _) (mem_univ _)]
    ring

/-! ### Without weakest-link focus: the mean -/

/-- **(sP4b) does not follow**: `fleetMean 1`, F with the mean in place of the sum, satisfies
(sP1b), (sP2a), (sP3a), (sP5e), (sP6a), (sP7a) and (sP8), but not (sP4b): a second robot of any
steerability `x ≥ 2` raises the aggregate of a fleet of one robot of steerability 0 by more than
1/2.

The result is the conjunction of these statements. -/
theorem indep_sP4b : ¬ AxiomSP4b univ (fleetMean 1) ∧ AxiomSP1b univ (fleetMean 1) ∧
    AxiomSP2a univ (fleetMean 1) ∧ AxiomSP3a univ (fleetMean 1) ∧ AxiomSP5e univ (fleetMean 1) ∧
    AxiomSP6a univ (fleetMean 1) ∧ AxiomSP7a univ (fleetMean 1) ∧ AxiomSP8 univ (fleetMean 1) := by
  have hF : FleetMeanForm univ (fleetMean 1) :=
    ⟨1, 1, one_pos, one_pos, fun l _ _ => (one_mul _).symm⟩
  obtain ⟨h1, h2, h3, h5, h6, h8⟩ := axioms_of_fleetMeanForm hF
  refine ⟨fun h4 => ?_, h1, h2, h3, h5, h6, axiomSP7a_of_fleetMeanForm hF, h8⟩
  obtain ⟨B, hB⟩ := h4 [0] (List.cons_ne_nil _ _) (valuesIn_univ _) (1 / 2) (by norm_num)
  have h := hB (max B 1 + 1) (mem_univ _) (by linarith [le_max_left B 1])
  have hx : (2 : ℝ) ≤ max B 1 + 1 := by linarith [le_max_right B 1]
  set x := max B 1 + 1
  have hs : (2 : ℝ) ^ (-(1 : ℝ) * x) ≤ 1 / 4 := by
    refine (Real.rpow_le_rpow_of_exponent_le one_le_two (show -(1 : ℝ) * x ≤ -2 by linarith)).trans
      ?_
    rw [Real.rpow_neg two_pos.le, Real.rpow_two]
    norm_num
  have hs0 : (0 : ℝ) < (2 : ℝ) ^ (-(1 : ℝ) * x) := Real.rpow_pos_of_pos two_pos _
  have e : fleetMean 1 ([0] ++ [x]) - fleetMean 1 [0]
      = -Real.logb 2 ((1 + (2 : ℝ) ^ (-(1 : ℝ) * x)) / 2) := by
    simp only [fleetMean, List.singleton_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, List.length_cons, List.length_nil, mul_zero, Real.rpow_zero, add_zero]
    norm_num
  have hlog : Real.logb 2 ((1 + (2 : ℝ) ^ (-(1 : ℝ) * x)) / 2) ≤ -(1 / 2) := by
    rw [Real.logb_le_iff_le_rpow one_lt_two (by linarith)]
    have h5 : ((5 : ℝ) / 8) ≤ (2 : ℝ) ^ (-(1 / 2) : ℝ) := by
      rw [Real.rpow_neg two_pos.le, ← Real.sqrt_eq_rpow, le_inv_comm₀ (by norm_num)
        (Real.sqrt_pos.2 two_pos)]
      exact (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
    linarith
  rw [e] at h
  have := (abs_lt.1 h).2
  linarith

/-! ### Without delay invariance: another generator -/

/-- the generator `h v = 2^(−v) + 2^(−2v)` of the model that violates (sP5n).

* `v`: the value

The result is `2^(−v) + 2^(−2v)`. -/
noncomputable def twoRate (v : ℝ) : ℝ := (2 : ℝ) ^ (-(1 : ℝ) * v) + (2 : ℝ) ^ (-(2 : ℝ) * v)

/-- the functional `h⁻¹(∑_r h(v_r))` with `h v = 2^(−v) + 2^(−2v)` (the model that violates
(sP5n)); the inverse of `t + t²` for `t > 0` is `(√(1 + 4 s) − 1)/2`.

* `l`: the list of the robots' values

The result is `−log₂ ((√(1 + 4 ∑_r h(v_r)) − 1)/2)`. -/
noncomputable def fleetTwoRate (l : List ℝ) : ℝ :=
  -Real.logb 2 ((Real.sqrt (1 + 4 * (l.map twoRate).sum) - 1) / 2)

/-- the outer function of `fleetTwoRate` is strictly decreasing.

* `s`, `t`: two positive sums (implicit)
* `hs`: `0 < s`
* `hst`: `s < t`

The result is `−log₂ ((√(1 + 4t) − 1)/2) < −log₂ ((√(1 + 4s) − 1)/2)`. -/
theorem fleetTwoRate_outer_lt {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    -Real.logb 2 ((Real.sqrt (1 + 4 * t) - 1) / 2)
      < -Real.logb 2 ((Real.sqrt (1 + 4 * s) - 1) / 2) := by
  have h1 : 1 < Real.sqrt (1 + 4 * s) := by
    rw [Real.lt_sqrt zero_le_one]; linarith
  have h2 : Real.sqrt (1 + 4 * s) < Real.sqrt (1 + 4 * t) :=
    Real.sqrt_lt_sqrt (by linarith) (by linarith)
  exact neg_lt_neg (Real.logb_lt_logb one_lt_two (by linarith) (by linarith))

/-- **(sP5n) does not follow**: the functional `h⁻¹(∑_r h(v_r))` with `h v = 2^(−v) + 2^(−2v)`
satisfies (sP1a), (sP2a), (sP3a), (sP4b), (sP6a), (sP7a) and (sP8), but not (sP5n): the fleet
`(2, 2, 2)` is less steerable than `(1, 4, 4)`, and after a loss of 3 for every robot it is more
steerable.

The result is the conjunction of these statements. -/
theorem indep_sP5n : ¬ AxiomSP5n univ fleetTwoRate ∧ AxiomSP1a univ fleetTwoRate ∧
    AxiomSP2a univ fleetTwoRate ∧ AxiomSP3a univ fleetTwoRate ∧ AxiomSP4b univ fleetTwoRate ∧
    AxiomSP6a univ fleetTwoRate ∧ AxiomSP7a univ fleetTwoRate ∧ AxiomSP8 univ fleetTwoRate := by
  have hsep : SepForm univ fleetTwoRate
      (fun _ s => -Real.logb 2 ((Real.sqrt (1 + 4 * s) - 1) / 2)) (fun _ => twoRate) :=
    fun l _ _ => by rw [fleetTwoRate, mapIdx_const]
  have hpos : ∀ v, 0 < twoRate v := fun v =>
    add_pos (Real.rpow_pos_of_pos two_pos _) (Real.rpow_pos_of_pos two_pos _)
  have hsum : ∀ l : List ℝ, l ≠ [] → 0 < (l.map twoRate).sum := fun l hl =>
    List.sum_pos _ (fun x hx => by
      obtain ⟨v, -, rfl⟩ := List.mem_map.1 hx
      exact hpos v) (by simpa using hl)
  have hS : ∀ l : List ℝ, l ≠ [] → ValuesIn univ l →
      (l.mapIdx fun _ => twoRate).sum ∈ Ioi (0 : ℝ) := fun l hl _ => by
    rw [mapIdx_const]; exact hsum l hl
  have hG : ∀ n : ℕ, 0 < n →
      StrictAntiOn (fun s => -Real.logb 2 ((Real.sqrt (1 + 4 * s) - 1) / 2)) (Ioi (0 : ℝ)) :=
    fun _ _ s hs t _ hst => fleetTwoRate_outer_lt hs hst
  have hGc : ContinuousOn (fun s => -Real.logb 2 ((Real.sqrt (1 + 4 * s) - 1) / 2))
      (Ioi (0 : ℝ)) := by
    have hc : Continuous fun s : ℝ => (Real.sqrt (1 + 4 * s) - 1) / 2 := by fun_prop
    refine (hc.continuousOn.logb fun s hs => ?_).neg
    have h1 : 1 < Real.sqrt (1 + 4 * s) := by
      rw [Real.lt_sqrt zero_le_one]; linarith [mem_Ioi.1 hs]
    exact (div_pos (by linarith) two_pos).ne'
  have hexp : ∀ c : ℝ, c < 0 → Continuous fun v : ℝ => (2 : ℝ) ^ (c * v) := fun c _ =>
    (Real.continuous_const_rpow two_ne_zero).comp (continuous_const.mul continuous_id)
  have hlim : ∀ c : ℝ, c < 0 → Filter.Tendsto (fun v : ℝ => (2 : ℝ) ^ (c * v)) Filter.atTop
      (nhds 0) := fun c hc => (tendsto_rpow_atBot_of_base_gt_one 2 one_lt_two).comp
    (Filter.tendsto_id.const_mul_atTop_of_neg hc)
  have hone : ∀ x : ℝ, fleetTwoRate [x] = x := by
    intro x
    have ht : 0 < (2 : ℝ) ^ (-(1 : ℝ) * x) := Real.rpow_pos_of_pos two_pos _
    have e : (2 : ℝ) ^ (-(2 : ℝ) * x) = ((2 : ℝ) ^ (-(1 : ℝ) * x)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
      congr 1
      push_cast
      ring
    rw [fleetTwoRate, List.map_singleton, List.sum_singleton, twoRate, e,
      show 1 + 4 * ((2 : ℝ) ^ (-(1 : ℝ) * x) + ((2 : ℝ) ^ (-(1 : ℝ) * x)) ^ 2)
        = (1 + 2 * (2 : ℝ) ^ (-(1 : ℝ) * x)) ^ 2 by ring, Real.sqrt_sq (by linarith),
      show (1 + 2 * (2 : ℝ) ^ (-(1 : ℝ) * x) - 1) / 2 = (2 : ℝ) ^ (-(1 : ℝ) * x) by ring,
      Real.logb_rpow two_pos (by norm_num)]
    ring
  have hneg1 : -(1 : ℝ) < 0 := by norm_num
  have hneg2 : -(2 : ℝ) < 0 := by norm_num
  refine ⟨fun h5 => ?_, hsep.sP1a, ⟨hsep.increasing hS (fun _ x _ y _ hxy => ?_) hG,
    hsep.continuous hS (fun _ => ((hexp _ hneg1).add (hexp _ hneg2)).continuousOn)
      fun _ _ => hGc⟩, hsep.sP3a hS hG,
    hsep.sP4b hS (lim_of_tendsto hGc (fun _ x _ => (hpos x).le) fun _ => ?_),
    hsep.sP6a hS hG fun _ _ _ u _ v _ δ hδ hle => ?_,
    hsep.sP7a hS hG (x₁ := 0) (x₂ := 1) (mem_univ _) (mem_univ _) one_pos (fun _ _ => ?_)
      fun _ x _ => (hpos x).le, fun x _ y _ _ => by rw [hone, hone, hone]⟩
  · have p : ∀ (n : ℕ) (x : ℝ), x = n → (2 : ℝ) ^ x = 2 ^ n := fun n x hx => by
      rw [hx, Real.rpow_natCast]
    have q : ∀ (n : ℕ) (x : ℝ), x = -n → (2 : ℝ) ^ x = (2 ^ n)⁻¹ := fun n x hx => by
      rw [hx, Real.rpow_neg two_pos.le, Real.rpow_natCast]
    have t2 : twoRate 2 = 5 / 16 := by
      rw [twoRate, q 2 _ (by norm_num), q 4 _ (by norm_num)]; norm_num
    have t1 : twoRate 1 = 3 / 4 := by
      rw [twoRate, q 1 _ (by norm_num), q 2 _ (by norm_num)]; norm_num
    have t4 : twoRate 4 = 17 / 256 := by
      rw [twoRate, q 4 _ (by norm_num), q 8 _ (by norm_num)]; norm_num
    have m1 : twoRate (-1) = 6 := by
      rw [twoRate, p 1 _ (by norm_num), p 2 _ (by norm_num)]; norm_num
    have m2 : twoRate (-2) = 20 := by
      rw [twoRate, p 2 _ (by norm_num), p 4 _ (by norm_num)]; norm_num
    have before : fleetTwoRate [2, 2, 2] < fleetTwoRate [1, 4, 4] := by
      refine fleetTwoRate_outer_lt (hsum _ (List.cons_ne_nil _ _)) ?_
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, t1, t2, t4]
      norm_num
    have after : fleetTwoRate [-2, 1, 1] < fleetTwoRate [-1, -1, -1] := by
      refine fleetTwoRate_outer_lt (hsum _ (List.cons_ne_nil _ _)) ?_
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, t1, m1, m2]
      norm_num
    have h := h5 [2, 2, 2] [1, 4, 4] (-3) (by norm_num) rfl (valuesIn_univ _) (valuesIn_univ _)
      (valuesIn_univ _) (valuesIn_univ _) before
    simp only [List.map_cons, List.map_nil] at h
    norm_num at h
    exact lt_asymm h after
  · exact add_lt_add (Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith))
      (Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith))
  · have := (hlim _ hneg1).add (hlim _ hneg2)
    rw [add_zero] at this
    exact this
  · have h₁ := rpow_transfer_lt _ hneg1 u v δ hδ hle
    have h₂ := rpow_transfer_lt _ hneg2 u v δ hδ hle
    unfold twoRate
    linarith
  · simp only [twoRate, mul_zero, mul_one, Real.rpow_zero]
    rw [Real.rpow_neg_one, Real.rpow_neg two_pos.le, Real.rpow_two]
    norm_num

/-! ### Without additivity for a single robot: a constant added -/

/-- **(sP8) does not follow**: `fleet 1 + 1` satisfies (sP1a), (sP2a), (sP3a), (sP4b), (sP5e),
(sP6a) and (sP7a), but not (sP8).

The result is the conjunction of these statements. -/
theorem indep_sP8 : ¬ AxiomSP8 univ (fun l => fleet 1 l + 1) ∧
    AxiomSP1a univ (fun l => fleet 1 l + 1) ∧ AxiomSP2a univ (fun l => fleet 1 l + 1) ∧
    AxiomSP3a univ (fun l => fleet 1 l + 1) ∧ AxiomSP4b univ (fun l => fleet 1 l + 1) ∧
    AxiomSP5e univ (fun l => fleet 1 l + 1) ∧ AxiomSP6a univ (fun l => fleet 1 l + 1) ∧
    AxiomSP7a univ (fun l => fleet 1 l + 1) := by
  have hF : FleetSumForm univ (fleet 1) :=
    ⟨1, 1, one_pos, one_pos, fun l _ _ => (one_mul _).symm⟩
  have h4 := (axioms_of_fleetSumForm hF).2.2.2.1
  obtain ⟨-, h1, h2, h3, h5, h6, h7⟩ := expForm_axioms (D := univ) (Φ := fun l => fleet 1 l + 1)
    (κ := 1) (ξ := 1) (c := 1) (N := fun _ => 1) one_pos one_pos (fun _ _ => one_pos)
    fun l _ _ => by simp only [fleet, one_mul, div_one]
  refine ⟨fun h8 => ?_, h1, h2, h3, fun l hne hl ε hε => ?_, h5, h6,
    h7 ⟨0, mem_univ _, 1, mem_univ _, by norm_num⟩⟩
  · have := h8 0 (mem_univ _) 0 (mem_univ _) (mem_univ _)
    simp only [add_zero, fleet_singleton one_ne_zero] at this
    norm_num at this
  · obtain ⟨B, hB⟩ := h4 l hne hl ε hε
    exact ⟨B, fun x hx hBx => by simpa only [add_sub_add_right_eq_sub] using hB x hx hBx⟩

/-! ### The six axioms together -/

/-- **The six axioms of the fleet aggregate F are independent**: for each of the six axioms of
`fleetSumForm_iff` there is a functional on the lists of reals that violates it and satisfies the
other five.  So none of the six can be left out of the characterisation.  Status [proved in Lean,
standard axioms only].

* `i`: the number of the axiom

The result is a functional `Φ` with `¬ sixAxioms Φ i` and `sixAxioms Φ j` for all `j ≠ i`. -/
theorem sixAxioms_independent :
    ∀ i, ∃ Φ : List ℝ → ℝ, ¬ sixAxioms Φ i ∧ ∀ j, j ≠ i → sixAxioms Φ j := by
  have pack : ∀ (Φ : List ℝ → ℝ) (i : Fin 6), ¬ sixAxioms Φ i → (∀ j, j ≠ i → sixAxioms Φ j) →
      ∃ Φ : List ℝ → ℝ, ¬ sixAxioms Φ i ∧ ∀ j, j ≠ i → sixAxioms Φ j :=
    fun Φ _ h h' => ⟨Φ, h, h'⟩
  obtain ⟨a1, a2, a3, a4, a5, -, a8, -⟩ := indep_sP1a
  obtain ⟨b2, b1, -, b3, b4, b5, -, b8⟩ := indep_increasing
  obtain ⟨c3, c1, c2, c4, c5, -, -, c8⟩ := indep_sP3a
  obtain ⟨d4, d1, d2, d3, d5, -, -, d8⟩ := indep_sP4b
  obtain ⟨e5, e1, e2, e3, e4, -, -, e8⟩ := indep_sP5n
  obtain ⟨f8, f1, f2, f3, f4, f5, -, -⟩ := indep_sP8
  intro i
  fin_cases i
  · refine pack _ _ a1 fun j hj => ?_
    fin_cases j
    exacts [absurd rfl hj, a2.1, a3, a4, a5.sP5n, a8]
  · refine pack (fun _ => 0) _ b2 fun j hj => ?_
    fin_cases j
    exacts [b1.sP1a, absurd rfl hj, b3, b4, b5.sP5n, b8]
  · refine pack _ _ c3 fun j hj => ?_
    fin_cases j
    exacts [c1, c2.1, absurd rfl hj, c4, c5.sP5n, c8]
  · refine pack _ _ d4 fun j hj => ?_
    fin_cases j
    exacts [d1.sP1a, d2.1, d3, absurd rfl hj, d5.sP5n, d8]
  · refine pack _ _ e5 fun j hj => ?_
    fin_cases j
    exacts [e1, e2.1, e3, e4, absurd rfl hj, e8]
  · refine pack (fun l => fleet 1 l + 1) _ f8 fun j hj => ?_
    fin_cases j
    exacts [f1, f2.1, f3, f4, f5.sP5n, absurd rfl hj]

end Steerability

end SafeAgents

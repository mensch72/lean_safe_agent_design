import SafeAgents.Steer.StrategicFleetSuff

/-!
# Several robots: every further robot costs an amount of its own

For the steerability `F` of a fleet one axiom says that a robot that is very easy to steer hardly
counts: if one more robot joins and its steerability grows without bound, `F` tends to what it was
before (`AxiomSP4b`). This file studies the versions in which `F` tends to a smaller number then:
a further robot costs something, however easy it is to steer.

* `AxiomSP4c δ`: if one more robot joins a fleet of `n` robots and its steerability grows without
  bound, `F` tends to `F − δ_n`, where `F` is what it was before.
* **`fleetCost_iff`: with this axiom in the place of the other one, the axioms for the fleet and the
  unit hold exactly for `F = −(1/ξ) log₂ ∑_r 2^(−ξ S_r) − (δ_1 + … + δ_(n−1))`** with one `ξ > 0`.
  So with a fixed amount `δ` for each further robot, `F` is the form without it, less `δ (n − 1)`
  (`fleetCost_const`). All other axioms for a fleet hold for it (`fleetCost_meets`).
* The axiom that is replaced holds for these versions exactly if every `δ_n` is 0
  (`fleetCost_sP4b_iff`), and every further robot lowers `F` by at least `d` exactly if every `δ_n`
  is at least `d` (`fleetCost_entry_iff`; `fleetCost_fixed` for a fixed amount).
* The mean in the place of the sum belongs to the family, too: there a further robot that is very
  easy to steer adds `(1/ξ) log₂ ((n + 1)/n)` (`fleetMean_eq_fleetCost`).

Definitions: `entryCost`, `fleetCost`, `AxiomSP4c`, `EntryAtLeast`.
-/

namespace SafeAgents

namespace Steerability

open Set

variable {Φ : List ℝ → ℝ}

/-- **What the robots after the first one cost together.**

* `δ`: what the robot costs that joins a fleet of `n`, for each `n`
* `n`: the number of robots

The result is `δ_1 + … + δ_(n−1)`. -/
noncomputable def entryCost (δ : ℕ → ℝ) (n : ℕ) : ℝ := ∑ j ∈ Finset.Ico 1 n, δ j

/-- **The steerability of a fleet in which every further robot costs an amount of its own.**

* `δ`: what the robot costs that joins a fleet of `n`, for each `n`
* `ξ`: the parameter of the sum form
* `l`: the steerabilities of the robots

The result is a real number. -/
noncomputable def fleetCost (δ : ℕ → ℝ) (ξ : ℝ) (l : List ℝ) : ℝ :=
  fleet ξ l - entryCost δ l.length

/-- **A further robot that is very easy to steer costs `δ_n`**, where `n` is the number of robots
before it joins.

* `D`: the values that a steerability may have
* `δ`: the amounts
* `Φ`: the steerability of a fleet

The result is a proposition; for `δ = 0` it is `AxiomSP4b`. -/
def AxiomSP4c (D : Set ℝ) (δ : ℕ → ℝ) (Φ : List ℝ → ℝ) : Prop :=
  ∀ l : List ℝ, l ≠ [] → ValuesIn D l → ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ x ∈ D, B < x →
    |Φ (l ++ [x]) - (Φ l - δ l.length)| < ε

/-- **Every further robot lowers the steerability of the fleet by at least `d`.**

* `D`: the values that a steerability may have
* `d`: the amount
* `Φ`: the steerability of a fleet

The result is a proposition. -/
def EntryAtLeast (D : Set ℝ) (d : ℝ) (Φ : List ℝ → ℝ) : Prop :=
  ∀ l : List ℝ, l ≠ [] → ValuesIn D l → ∀ x ∈ D, Φ (l ++ [x]) ≤ Φ l - d

/-! ### The amounts -/

/-- a single robot costs nothing beside its steerability.

* `δ`: the amounts

The result is the equation. -/
theorem entryCost_one (δ : ℕ → ℝ) : entryCost δ 1 = 0 := by simp [entryCost]

/-- one more robot adds its amount.

* `δ`: the amounts
* `n`, `hn`: the number of robots before (implicit), at least 1

The result is the equation. -/
theorem entryCost_succ (δ : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    entryCost δ (n + 1) = entryCost δ n + δ n := Finset.sum_Ico_succ_top hn _

/-- **A fixed amount for every further robot**: `n` robots cost `δ (n − 1)`.

* `d`: the amount
* `ξ`: the parameter of the sum form
* `l`, `hl`: the steerabilities of the robots (the first implicit), at least one

The result is the equation. -/
theorem fleetCost_const (d ξ : ℝ) {l : List ℝ} (hl : l ≠ []) :
    fleetCost (fun _ => d) ξ l = fleet ξ l - d * (l.length - 1) := by
  have h1 : 1 ≤ l.length := List.length_pos_iff.2 hl
  rw [fleetCost, entryCost, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub h1]
  push_cast
  ring

/-! ### The form -/

/-- **An amount that reads the number of robots only changes no axiom but one.** If `Ψ` is `Φ` plus
`entryCost δ n`, the axioms with `AxiomSP4c δ` hold for `Φ` exactly if those with `AxiomSP4b` hold
for `Ψ`.

* `Φ`: the steerability of a fleet
* `δ`: the amounts

The result is the equivalence. -/
theorem costAxioms_iff (Φ : List ℝ → ℝ) (δ : ℕ → ℝ) :
    (AxiomSP1a univ Φ ∧ SPIncreasing univ Φ ∧ AxiomSP3a univ Φ ∧ AxiomSP4c univ δ Φ ∧
      AxiomSP5n univ Φ ∧ AxiomSP8 univ Φ) ↔
    (AxiomSP1a univ (fun l => Φ l + entryCost δ l.length) ∧
      SPIncreasing univ (fun l => Φ l + entryCost δ l.length) ∧
      AxiomSP3a univ (fun l => Φ l + entryCost δ l.length) ∧
      AxiomSP4b univ (fun l => Φ l + entryCost δ l.length) ∧
      AxiomSP5n univ (fun l => Φ l + entryCost δ l.length) ∧
      AxiomSP8 univ (fun l => Φ l + entryCost δ l.length)) := by
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))))
  · refine forall₄_congr fun l l' _ hp => ?_
    simp only [hp.length_eq, add_left_inj]
  · refine forall₄_congr fun l₁ l₂ x y => forall₂_congr fun _ _ => forall₃_congr fun _ _ _ => ?_
    simp only [List.length_append, List.length_cons, add_lt_add_iff_right]
  · refine forall₄_congr fun l₁ l₂ m₁ m₂ => forall₄_congr fun z z' h1 h2 => ?_
    simp only [List.length_append, List.length_cons, h1, h2, add_lt_add_iff_right]
  · refine forall₃_congr fun l hl _ => forall₂_congr fun ε _ => exists_congr fun B =>
      forall₃_congr fun x _ _ => ?_
    simp only [List.length_append, List.length_singleton,
      entryCost_succ δ (List.length_pos_iff.2 hl)]
    rw [show Φ (l ++ [x]) + (entryCost δ l.length + δ l.length) - (Φ l + entryCost δ l.length) =
      Φ (l ++ [x]) - (Φ l - δ l.length) by ring]
  · refine forall₄_congr fun l l' d _ => forall₃_congr fun hlen _ _ => ?_
    simp only [List.length_map, hlen, add_lt_add_iff_right]
  · refine forall₄_congr fun x _ y _ => ?_
    simp only [List.length_singleton, entryCost_one, add_zero]

/-- **The axioms for a fleet in which a further robot that is very easy to steer costs `δ_n`** hold
exactly for the sum form less these amounts.

* `Φ`: the steerability of a fleet (implicit)
* `δ`: the amounts

The result is the equivalence, with a positive factor `κ` that the unit fixes (`fleetCost_iff`). -/
theorem fleetCostForm_iff (δ : ℕ → ℝ) :
    (∃ κ ξ : ℝ, 0 < κ ∧ 0 < ξ ∧ ∀ l : List ℝ, l ≠ [] →
      Φ l = κ * fleet ξ l - entryCost δ l.length) ↔
    AxiomSP1a univ Φ ∧ SPIncreasing univ Φ ∧ AxiomSP3a univ Φ ∧ AxiomSP4c univ δ Φ ∧
      AxiomSP5n univ Φ ∧ AxiomSP8 univ Φ := by
  rw [costAxioms_iff, ← fleetSumForm_iff, FleetSumForm]
  refine exists_congr fun κ => exists_congr fun ξ => and_congr_right fun _ => and_congr_right
    fun _ => forall₂_congr fun l _ => ?_
  exact ⟨fun h _ => by rw [h]; ring, fun h => by linarith [h (valuesIn_univ l)]⟩

/-- **The same with the unit**: if a single robot with `S = 1` gives `F = 1`, exactly `fleetCost δ
ξ` with one `ξ > 0` is left.

* `Φ`: the steerability of a fleet (implicit)
* `δ`: the amounts

The result is the equivalence. -/
theorem fleetCost_iff (δ : ℕ → ℝ) :
    (∃ ξ : ℝ, 0 < ξ ∧ ∀ l : List ℝ, l ≠ [] → Φ l = fleetCost δ ξ l) ↔
    (AxiomSP1a univ Φ ∧ SPIncreasing univ Φ ∧ AxiomSP3a univ Φ ∧ AxiomSP4c univ δ Φ ∧
      AxiomSP5n univ Φ ∧ AxiomSP8 univ Φ) ∧ Φ [1] = 1 := by
  rw [← fleetCostForm_iff]
  constructor
  · rintro ⟨ξ, hξ, h⟩
    refine ⟨⟨1, ξ, one_pos, hξ, fun l hl => by rw [h l hl, fleetCost, one_mul]⟩, ?_⟩
    rw [h _ (by simp), fleetCost, fleet_singleton hξ.ne', List.length_singleton, entryCost_one,
      sub_zero]
  · rintro ⟨⟨κ, ξ, -, hξ, h⟩, hu⟩
    have hκ : κ = 1 := by
      have h1 := h [1] (by simp)
      rw [hu, fleet_singleton hξ.ne', List.length_singleton, entryCost_one] at h1
      linarith
    exact ⟨ξ, hξ, fun l hl => by rw [h l hl, hκ, one_mul, fleetCost]⟩

/-! ### Which amounts meet which axiom -/

/-- the sum form with costs meets `AxiomSP4c` for its amounts.

* `δ`: the amounts
* `ξ`, `hξ`: the parameter of the sum form (implicit), positive

The result is `AxiomSP4c univ δ (fleetCost δ ξ)`. -/
theorem fleetCost_sP4c (δ : ℕ → ℝ) {ξ : ℝ} (hξ : 0 < ξ) : AxiomSP4c univ δ (fleetCost δ ξ) :=
  ((fleetCost_iff δ).1 ⟨ξ, hξ, fun _ _ => rfl⟩).1.2.2.2.1

/-- **"A robot that is very easy to steer hardly counts" holds exactly if no amount differs from
0.**

* `δ`: the amounts
* `ξ`, `hξ`: the parameter of the sum form (implicit), positive

The result is the equivalence. -/
theorem fleetCost_sP4b_iff (δ : ℕ → ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    AxiomSP4b univ (fleetCost δ ξ) ↔ ∀ n, 1 ≤ n → δ n = 0 := by
  refine ⟨fun h n hn => ?_, fun h l hl hv ε hε => ?_⟩
  · by_contra hne
    have hl : List.replicate n (0 : ℝ) ≠ [] := fun e => by simp at e; omega
    have hpos : 0 < |δ n| / 2 := by positivity
    obtain ⟨B, hB⟩ := h _ hl (valuesIn_univ _) _ hpos
    obtain ⟨B', hB'⟩ := fleetCost_sP4c δ hξ _ hl (valuesIn_univ _) _ hpos
    have h1 := hB (max B B' + 1) (mem_univ _) (by linarith [le_max_left B B'])
    have h2 := hB' (max B B' + 1) (mem_univ _) (by linarith [le_max_right B B'])
    rw [List.length_replicate] at h2
    have h3 := abs_sub_lt_iff.1 h1
    have h4 := abs_sub_lt_iff.1 h2
    rcases abs_cases (δ n) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at h3 h4 <;> linarith
  · obtain ⟨B, hB⟩ := fleetCost_sP4c δ hξ l hl hv ε hε
    refine ⟨B, fun x hx hBx => ?_⟩
    have := hB x hx hBx
    rwa [h _ (List.length_pos_iff.2 hl), sub_zero] at this

/-- one more robot lowers the sum form.

* `ξ`, `hξ`: the parameter (implicit), positive
* `l`, `hl`: a fleet (implicit) with at least one robot
* `x`: the steerability of the further robot

The result is the inequality. -/
theorem fleet_append_le {ξ : ℝ} (hξ : 0 < ξ) {l : List ℝ} (hl : l ≠ []) (x : ℝ) :
    fleet ξ (l ++ [x]) ≤ fleet ξ l := by
  have hs : 0 < (l.map fun v => (2 : ℝ) ^ (-ξ * v)).sum := by
    simpa only [neg_mul] using sum_exp_pos ξ hl
  rw [fleet, fleet, List.map_append, List.sum_append, neg_mul, neg_mul]
  refine neg_le_neg (mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le one_lt_two ?_ ?_)
    (one_div_pos.2 hξ).le)
  · exact hs
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact le_add_of_nonneg_right (Real.rpow_pos_of_pos two_pos _).le

/-- **Every further robot lowers `F` by at least `d` exactly if every amount is at least `d`.**

* `δ`: the amounts
* `ξ`, `hξ`: the parameter of the sum form (implicit), positive
* `d`: the bound

The result is the equivalence. -/
theorem fleetCost_entry_iff (δ : ℕ → ℝ) {ξ : ℝ} (hξ : 0 < ξ) (d : ℝ) :
    EntryAtLeast univ d (fleetCost δ ξ) ↔ ∀ n, 1 ≤ n → d ≤ δ n := by
  refine ⟨fun h n hn => ?_, fun h l hl _ x _ => ?_⟩
  · by_contra hlt
    have hl : List.replicate n (0 : ℝ) ≠ [] := fun e => by simp at e; omega
    obtain ⟨B, hB⟩ := fleetCost_sP4c δ hξ _ hl (valuesIn_univ _) (d - δ n) (by linarith)
    have h1 := hB (B + 1) (mem_univ _) (by linarith)
    rw [List.length_replicate] at h1
    have h2 := abs_sub_lt_iff.1 h1
    linarith [h _ hl (valuesIn_univ _) (B + 1) (mem_univ _)]
  · rw [fleetCost, fleetCost, List.length_append, List.length_singleton,
      entryCost_succ δ (List.length_pos_iff.2 hl)]
    linarith [fleet_append_le hξ hl x, h _ (List.length_pos_iff.2 hl)]

/-- **The sum form with costs meets every other axiom for a fleet**, whatever the amounts are: the
order of the robots does not matter; `F` rises with each steerability and is continuous; what two
fleets share does not matter; delay keeps the order, also for fleets of different sizes; evening out
two robots raises `F`; no gain of one robot makes up for a certain loss of another; for a single
robot `F` adds up; the unit.

* `δ`: the amounts
* `ξ`, `hξ`: the parameter of the sum form (implicit), positive

The result is the conjunction. -/
theorem fleetCost_meets (δ : ℕ → ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    AxiomSP1a univ (fleetCost δ ξ) ∧ AxiomSP2a univ (fleetCost δ ξ) ∧
      AxiomSP3a univ (fleetCost δ ξ) ∧ AxiomSP5e univ (fleetCost δ ξ) ∧
      AxiomSP6a univ (fleetCost δ ξ) ∧ AxiomSP7a univ (fleetCost δ ξ) ∧
      AxiomSP8 univ (fleetCost δ ξ) ∧ fleetCost δ ξ [1] = 1 := by
  obtain ⟨-, h1, h2, h3, h5, h6, h7⟩ := expForm_axioms (D := univ) (Φ := fleetCost δ ξ) (κ := 1)
    (c := 0) (N := fun n => (2 : ℝ) ^ (-ξ * entryCost δ n)) one_pos hξ
    (fun _ _ => Real.rpow_pos_of_pos two_pos _) (fun l hl _ => by
      have hs : 0 < (l.map fun v => (2 : ℝ) ^ (-ξ * v)).sum := by
        simpa only [neg_mul] using sum_exp_pos ξ hl
      rw [Real.logb_div hs.ne' (Real.rpow_pos_of_pos two_pos _).ne',
        Real.logb_rpow two_pos (by norm_num), fleetCost, fleet]
      field_simp
      ring)
  obtain ⟨⟨-, -, -, -, -, h8⟩, h9⟩ := (fleetCost_iff δ).1 ⟨ξ, hξ, fun _ _ => rfl⟩
  exact ⟨h1, h2, h3, h5, h6, h7 ⟨0, mem_univ _, 1 / ξ, mem_univ _, by rw [zero_add]⟩, h8, h9⟩

/-- **A fixed amount `d > 0` for every further robot**: each of them lowers `F` by at least `d`, and
so a robot that is very easy to steer does count; every other axiom holds (`fleetCost_meets`).

* `d`, `hd`: the amount (implicit), positive
* `ξ`, `hξ`: the parameter of the sum form (implicit), positive

The result is the conjunction. -/
theorem fleetCost_fixed {d ξ : ℝ} (hd : 0 < d) (hξ : 0 < ξ) :
    EntryAtLeast univ d (fleetCost (fun _ => d) ξ) ∧ ¬ AxiomSP4b univ (fleetCost (fun _ => d) ξ) :=
  ⟨(fleetCost_entry_iff _ hξ d).2 fun _ _ => le_rfl,
    fun h => hd.ne' ((fleetCost_sP4b_iff _ hξ).1 h 1 le_rfl)⟩

/-- **The mean in the place of the sum is a version with amounts below 0**: a further robot that is
very easy to steer adds `(1/ξ) log₂ ((n + 1)/n)`.

* `ξ`: the parameter
* `l`, `hl`: a fleet (implicit) with at least one robot

The result is the equation. -/
theorem fleetMean_eq_fleetCost (ξ : ℝ) {l : List ℝ} (hl : l ≠ []) : fleetMean ξ l =
    fleetCost (fun n => -(1 / ξ) * (Real.logb 2 (n + 1 : ℕ) - Real.logb 2 n)) ξ l := by
  have hs : 0 < (l.map fun v => (2 : ℝ) ^ (-ξ * v)).sum := by
    simpa only [neg_mul] using sum_exp_pos ξ hl
  have hn : (0 : ℝ) < l.length := Nat.cast_pos.2 (List.length_pos_iff.2 hl)
  have key : ∀ n : ℕ, 1 ≤ n → entryCost (fun n => -(1 / ξ) * (Real.logb 2 (n + 1 : ℕ) -
      Real.logb 2 n)) n = -(1 / ξ) * Real.logb 2 n := fun n hn => by
    induction n, hn using Nat.le_induction with
    | base => rw [entryCost_one]; simp
    | succ n hn ih => rw [entryCost_succ _ hn, ih]; ring
  rw [fleetMean, fleetCost, fleet, key _ (List.length_pos_iff.2 hl),
    Real.logb_div hs.ne' hn.ne']
  ring

end Steerability

end SafeAgents

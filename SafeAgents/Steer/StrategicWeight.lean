import SafeAgents.Steer.StrategicFleetSuff

/-!
# Fleet aggregation without anonymity: the weighted aggregate (plan task 4.5, Prop. 14)

Section 7 of the steerability note drops Anonymity (sP1) and obtains, as its Proposition 14, the
weighted aggregate `−(1/ξ′) log₂ ∑_r w_r 2^(−ξ′ S_r)` with a weight `w_r > 0` for each robot.  In
these files a robot is a place in the list of values, so the weights are a function of the place,
and the fleets are the first `n` robots for any `n`.  This file holds the form and what it
satisfies; that the axioms imply the form is in `Trial/Steer/StrategicWeightNec.lean`.

* **The form**: `fleetW`, `FleetWeightForm`; the second form of the note's equation, with the
  requirement `ω_r = (1/ξ′) log₂ w_r` taken off each robot's steerability, is `fleetW_offset`.
* **The form satisfies** (sP2a), (sP3a), (sP4b), (sP5e) and (sP8) up to a constant
  (`AxiomSP8off`): `axioms_of_fleetWeightForm`.
* **When it satisfies the other axioms**: (sP8) as stated iff the first robot has weight 1
  (`axiomSP8_weight_iff`); (sP1a) iff all weights are equal (`axiomSP1a_weight_iff`); (sP6a) iff
  all weights are equal (`axiomSP6a_weight_iff`, and `fleetW_sP6_iff` for fleets of `n` robots),
  which is the last claim of Proposition 14; (sP7a), which asks for one loss that serves for all
  fleets, iff the ratios of the weights are bounded (`axiomSP7a_weight_iff`).
* **The step of the note's proof**: a transfer of `δ` between robots with the values `y + 2δ` and
  `y` raises the aggregate iff `w_j < w_i 2^(ξ δ)` (`fleetW_transfer_lt_iff`).
-/

namespace SafeAgents

namespace Steerability

open Set

variable {D : Set ℝ} {Φ : List ℝ → ℝ} {κ ξ : ℝ} {w : ℕ → ℝ}

/-! ### The form -/

/-- the terms of the weighted sum: `w_i 2^(−ξ v)` for robot `i` with the value `v` (a device).

* `ξ`: the rate
* `w`: the weight of each robot

The result is that function of the robot and its value. -/
noncomputable def wTerm (ξ : ℝ) (w : ℕ → ℝ) : ℕ → ℝ → ℝ := fun i v => w i * (2 : ℝ) ^ (-ξ * v)

/-- **The weighted fleet aggregate** of Proposition 14 of the note:
`−(1/ξ′) log₂ ∑_i w_i 2^(−ξ′ v_i)`.  With all weights 1 it is `fleet` (`fleetW_one`).

* `ξ'`: the parameter `ξ′ > 0` of the aggregate
* `w`: the weight `w_i > 0` of each robot `i`
* `vals`: the robots' values `v_i`

The result is that real number. -/
noncomputable def fleetW (ξ' : ℝ) (w : ℕ → ℝ) (vals : List ℝ) : ℝ :=
  -(1 / ξ') * Real.logb 2 (vals.mapIdx fun i v => w i * (2 : ℝ) ^ (-ξ' * v)).sum

/-- **The weighted sum form** (the conclusion of Proposition 14, up to the free scale): there are
`κ, ξ > 0` and weights `w_i > 0` with `Φ l = κ · fleetW ξ w l` for every non-empty `l`.

* `D`: the set of values that a robot's steerability can take
* `Φ`: the fleet functional

The result is that proposition. -/
def FleetWeightForm (D : Set ℝ) (Φ : List ℝ → ℝ) : Prop :=
  ∃ (κ ξ : ℝ) (w : ℕ → ℝ), 0 < κ ∧ 0 < ξ ∧ (∀ i, 0 < w i) ∧
    ∀ l : List ℝ, l ≠ [] → ValuesIn D l → Φ l = κ * fleetW ξ w l

/-- **Axiom (sP8) up to a constant**: for a single robot, what a product factor adds to the
aggregate does not depend on the other factor.  In a formula: `Φ [x + y] + Φ [0] = Φ [x] + Φ [y]`;
so `Φ [x] − Φ [0]` is additive.  A robot with the requirement `ω` has `Φ [x] = κ (x − ω)`, which
satisfies this axiom, and (sP8) only for `ω = 0`.

* `D`: the set of values that a robot's steerability can take
* `Φ`: the fleet functional

The result is that proposition. -/
def AxiomSP8off (D : Set ℝ) (Φ : List ℝ → ℝ) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, (0 : ℝ) ∈ D → x + y ∈ D → Φ [x + y] + Φ [0] = Φ [x] + Φ [y]

/-! ### The weighted sum -/

/-- the terms are positive.

* `ξ`: the rate (implicit)
* `w`: the weights (implicit)
* `hw`: the weights are positive
* `i`, `v`: the robot and its value

The result is `0 < w_i 2^(−ξ v)`. -/
theorem wTerm_pos (hw : ∀ i, 0 < w i) (i : ℕ) (v : ℝ) : 0 < wTerm ξ w i v :=
  mul_pos (hw i) (Real.rpow_pos_of_pos two_pos _)

/-- the weighted sum of a non-empty list is positive.

* `ξ`: the rate (implicit)
* `w`: the weights (implicit)
* `hw`: the weights are positive
* `l`: the list (implicit)
* `hl`: it is not empty

The result is `0 < ∑_i w_i 2^(−ξ v_i)`. -/
theorem wSum_pos (hw : ∀ i, 0 < w i) {l : List ℝ} (hl : l ≠ []) :
    0 < (l.mapIdx (wTerm ξ w)).sum := by
  refine List.sum_pos _ (fun x hx => ?_) (by simpa using hl)
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hx
  exact wTerm_pos hw _ _

/-- a common shift of the values is a common factor of the weighted sum.

* `ξ`, `d`: the rate and the shift
* `l`: the list
* `w`: the weights

The result is `∑_i w_i 2^(−ξ (v_i + d)) = 2^(−ξ d) ∑_i w_i 2^(−ξ v_i)`. -/
theorem wSum_shift (ξ d : ℝ) (l : List ℝ) : ∀ w : ℕ → ℝ,
    ((l.map (· + d)).mapIdx (wTerm ξ w)).sum
      = (2 : ℝ) ^ (-ξ * d) * (l.mapIdx (wTerm ξ w)).sum := by
  induction l with
  | nil => intro w; simp
  | cons x l ih =>
    intro w
    have e := ih fun i => w (i + 1)
    rw [List.map_cons, List.mapIdx_cons, List.mapIdx_cons, List.sum_cons, List.sum_cons]
    change _ + ((l.map (· + d)).mapIdx (wTerm ξ fun i => w (i + 1))).sum
      = _ * (_ + (l.mapIdx (wTerm ξ fun i => w (i + 1))).sum)
    rw [e, mul_add]
    congr 1
    simp only [wTerm]
    rw [mul_add, Real.rpow_add two_pos]
    ring

/-- the order of the weighted aggregate is the reverse order of the weighted sums.

* `ξ`: the rate (implicit)
* `w`: the weights (implicit)
* `hξ`: `0 < ξ`
* `hw`: the weights are positive
* `l`, `l'`: the two lists (implicit)
* `hl`, `hl'`: they are not empty

The result is: `fleetW ξ w l < fleetW ξ w l'` iff the sum of `l'` is less than that of `l`. -/
theorem fleetW_lt_iff (hξ : 0 < ξ) (hw : ∀ i, 0 < w i) {l l' : List ℝ} (hl : l ≠ [])
    (hl' : l' ≠ []) : fleetW ξ w l < fleetW ξ w l' ↔
      (l'.mapIdx (wTerm ξ w)).sum < (l.mapIdx (wTerm ξ w)).sum := by
  change -(1 / ξ) * Real.logb 2 (l.mapIdx (wTerm ξ w)).sum
    < -(1 / ξ) * Real.logb 2 (l'.mapIdx (wTerm ξ w)).sum ↔ _
  rw [mul_lt_mul_left_of_neg (neg_neg_of_pos (one_div_pos.2 hξ)),
    Real.logb_lt_logb_iff one_lt_two (wSum_pos hw hl') (wSum_pos hw hl)]

/-- **the shift law**: a common shift of the values shifts the weighted aggregate by as much.

* `ξ`: the rate (implicit)
* `w`: the weights (implicit)
* `hξ`: `ξ ≠ 0`
* `hw`: the weights are positive
* `l`: the list (implicit)
* `hl`: it is not empty
* `d`: the shift

The result is `fleetW ξ w (l + d) = fleetW ξ w l + d`. -/
theorem fleetW_shift (hξ : ξ ≠ 0) (hw : ∀ i, 0 < w i) {l : List ℝ} (hl : l ≠ []) (d : ℝ) :
    fleetW ξ w (l.map (· + d)) = fleetW ξ w l + d := by
  change -(1 / ξ) * Real.logb 2 ((l.map (· + d)).mapIdx (wTerm ξ w)).sum
    = -(1 / ξ) * Real.logb 2 (l.mapIdx (wTerm ξ w)).sum + d
  rw [wSum_shift, Real.logb_mul (Real.rpow_pos_of_pos two_pos _).ne' (wSum_pos hw hl).ne',
    Real.logb_rpow two_pos (by norm_num)]
  field_simp
  ring

/-- the weighted aggregate of a single robot is its value less its requirement.

* `ξ`: the rate (implicit)
* `w`: the weights (implicit)
* `hξ`: `ξ ≠ 0`
* `hw`: the weights are positive
* `x`: the value

The result is `fleetW ξ w [x] = x − (1/ξ) log₂ w_0`. -/
theorem fleetW_singleton (hξ : ξ ≠ 0) (hw : ∀ i, 0 < w i) (x : ℝ) :
    fleetW ξ w [x] = x - 1 / ξ * Real.logb 2 (w 0) := by
  rw [fleetW, List.mapIdx_singleton, List.sum_singleton,
    Real.logb_mul (hw 0).ne' (Real.rpow_pos_of_pos two_pos _).ne',
    Real.logb_rpow two_pos (by norm_num)]
  field_simp
  ring

/-- **The second form of the note's equation in Proposition 14**: with the requirement
`ω_i = (1/ξ) log₂ w_i` of robot `i`, the weighted aggregate is
`−(1/ξ) log₂ ∑_i 2^(−ξ (v_i − ω_i))`, a soft minimum of the surplus of each robot's steerability
over its requirement.

* `ξ`: the rate (implicit)
* `w`: the weights (implicit)
* `hξ`: `ξ ≠ 0`
* `hw`: the weights are positive
* `l`: the list

The result is that equation. -/
theorem fleetW_offset (hξ : ξ ≠ 0) (hw : ∀ i, 0 < w i) (l : List ℝ) :
    fleetW ξ w l = -(1 / ξ) * Real.logb 2
      (l.mapIdx fun i v => (2 : ℝ) ^ (-ξ * (v - 1 / ξ * Real.logb 2 (w i)))).sum := by
  have e : (fun (i : ℕ) (v : ℝ) => w i * (2 : ℝ) ^ (-ξ * v))
      = fun i v => (2 : ℝ) ^ (-ξ * (v - 1 / ξ * Real.logb 2 (w i))) := by
    funext i v
    rw [show -ξ * (v - 1 / ξ * Real.logb 2 (w i)) = Real.logb 2 (w i) + -ξ * v by
      field_simp; ring, Real.rpow_add two_pos, Real.rpow_logb two_pos (by norm_num) (hw i)]
  rw [fleetW, e]

/-- **with all weights 1 the weighted aggregate is the fleet aggregate F**.

* `ξ`: the rate
* `l`: the list

The result is `fleetW ξ 1 l = fleet ξ l`. -/
theorem fleetW_one (ξ : ℝ) (l : List ℝ) : fleetW ξ (fun _ => 1) l = fleet ξ l := by
  simp only [fleetW, fleet, one_mul, mapIdx_const]

/-! ### The axioms that the form satisfies -/

/-- **The weighted aggregate satisfies the axioms other than (sP1), (sP6) and (sP7)**
(sufficiency in the sense of decision 15): a positive multiple of `fleetW ξ w`, with `ξ > 0` and
positive weights, satisfies (sP2a), (sP3a), (sP4b), (sP5e) and (sP8) up to a constant, for any set
`D` of values.

* `D`: the set of values that a robot's steerability can take (implicit)
* `Φ`: the fleet functional (implicit)
* `h`: `Φ` has the weighted sum form on `D`

The result is the conjunction of these axioms. -/
theorem axioms_of_fleetWeightForm (h : FleetWeightForm D Φ) :
    AxiomSP2a D Φ ∧ AxiomSP3a D Φ ∧ AxiomSP4b D Φ ∧ AxiomSP5e D Φ ∧ AxiomSP8off D Φ := by
  obtain ⟨κ, ξ, w, hκ, hξ, hw, h⟩ := h
  have hsep : SepForm D Φ (fun _ t => κ * (-(1 / ξ) * Real.logb 2 t)) (wTerm ξ w) :=
    fun l hne hl => h l hne hl
  have hS : ∀ l : List ℝ, l ≠ [] → ValuesIn D l →
      (l.mapIdx (wTerm ξ w)).sum ∈ Ioi (0 : ℝ) := fun l hne _ => wSum_pos hw hne
  have hG : ∀ n, 0 < n →
      StrictAntiOn (fun t => κ * (-(1 / ξ) * Real.logb 2 t)) (Ioi (0 : ℝ)) := by
    intro n _ s hs t _ hst
    have := mul_lt_mul_of_neg_left (Real.logb_lt_logb one_lt_two (mem_Ioi.1 hs) hst)
      (neg_neg_of_pos (one_div_pos.2 hξ))
    exact mul_lt_mul_of_pos_left this hκ
  have hGc : ContinuousOn (fun t => κ * (-(1 / ξ) * Real.logb 2 t)) (Ioi (0 : ℝ)) :=
    continuousOn_const.mul (continuousOn_const.mul
      (continuousOn_id.logb fun t ht => (mem_Ioi.1 ht).ne'))
  have hφc : ∀ i, Continuous (wTerm ξ w i) := fun i =>
    continuous_const.mul ((Real.continuous_const_rpow two_ne_zero).comp
      (continuous_const.mul continuous_id))
  have h1 : ∀ x ∈ D, Φ [x] = κ * (x - 1 / ξ * Real.logb 2 (w 0)) := fun x hx => by
    rw [h _ (List.cons_ne_nil _ _) fun z hz => by rw [List.mem_singleton.1 hz]; exact hx,
      fleetW_singleton hξ.ne' hw]
  refine ⟨⟨hsep.increasing hS (fun i x _ y _ hxy => ?_) hG,
      hsep.continuous hS (fun i => (hφc i).continuousOn) fun _ _ => hGc⟩, hsep.sP3a hS hG,
    hsep.sP4b hS (lim_of_tendsto hGc (fun i x _ => (wTerm_pos hw i x).le) fun i => ?_),
    sP5e_of_shift (κ := κ) fun l hne hl d hld => ?_, fun x hx y hy h0 hxy => ?_⟩
  · exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_exponent_lt one_lt_two
      (mul_lt_mul_of_neg_left hxy (neg_neg_of_pos hξ))) (hw i)
  · have := ((tendsto_rpow_atBot_of_base_gt_one 2 one_lt_two).comp
      (Filter.tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hξ))).const_mul (w i)
    rw [mul_zero] at this
    exact this
  · rw [h _ (by simpa using hne) hld, h l hne hl, fleetW_shift hξ.ne' hw hne, mul_add]
  · rw [h1 _ hxy, h1 _ h0, h1 _ hx, h1 _ hy]
    ring

/-- **(sP8) as stated fixes the weight of the first robot**: a positive multiple of the weighted
aggregate is additive for the single robot 0 iff `w_0 = 1`.

* `Φ`: the fleet functional (implicit)
* `κ`: the factor (implicit)
* `ξ`: the rate (implicit)
* `w`: the weights (implicit)
* `hκ`, `hξ`: the factor and the rate are positive
* `hw`: the weights are positive
* `h`: `Φ l = κ · fleetW ξ w l` for non-empty `l`

The result is: `AxiomSP8 univ Φ ↔ w 0 = 1`. -/
theorem axiomSP8_weight_iff (hκ : 0 < κ) (hξ : 0 < ξ) (hw : ∀ i, 0 < w i)
    (h : ∀ l : List ℝ, l ≠ [] → Φ l = κ * fleetW ξ w l) : AxiomSP8 univ Φ ↔ w 0 = 1 := by
  have h1 : ∀ x, Φ [x] = κ * (x - 1 / ξ * Real.logb 2 (w 0)) := fun x => by
    rw [h _ (List.cons_ne_nil _ _), fleetW_singleton hξ.ne' hw]
  constructor
  · intro h8
    have e := h8 0 (mem_univ _) 0 (mem_univ _) (mem_univ _)
    rw [add_zero, h1 0] at e
    have e0 : κ * (1 / ξ * Real.logb 2 (w 0)) = 0 := by linarith
    refine Real.eq_one_of_pos_of_logb_eq_zero one_lt_two (hw 0) ?_
    rcases mul_eq_zero.1 e0 with e1 | e1
    · exact absurd e1 hκ.ne'
    · exact (mul_eq_zero.1 e1).resolve_left (one_div_pos.2 hξ).ne'
  · intro h0 x _ y _ _
    rw [h1, h1, h1, h0, Real.logb_one]
    ring

/-! ### Inequality aversion and anonymity -/

/-- **The step in the note's proof of the last claim of Proposition 14**: when `δ > 0` moves from
robot `j` with the value `y + 2δ` to robot `i` with the value `y`, the weighted aggregate rises iff
`w_j < w_i 2^(ξ δ)`.

* `ξ`: the rate (implicit)
* `w`: the weights (implicit)
* `hξ`: `0 < ξ`
* `hw`: the weights are positive
* `l`: the values before (implicit)
* `i`, `j`: the two robots (implicit)
* `hi`, `hj`, `hij`: they are two different places of `l`
* `y`, `δ`: the lower value and the amount moved (implicit)
* `hδ`: `0 < δ`
* `hy`, `hy'`: the values of robots `i` and `j` in `l`

The result is that equivalence; both robots have the value `y + δ` after the transfer. -/
theorem fleetW_transfer_lt_iff (hξ : 0 < ξ) (hw : ∀ i, 0 < w i) {l : List ℝ} {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (hij : i ≠ j) {y δ : ℝ} (hδ : 0 < δ)
    (hy : l.getD i 0 = y) (hy' : l.getD j 0 = y + 2 * δ) :
    fleetW ξ w l < fleetW ξ w ((l.set i (y + δ)).set j (y + δ)) ↔
      w j < w i * (2 : ℝ) ^ (ξ * δ) := by
  have hl : l ≠ [] := by rintro rfl; simp at hi
  rw [fleetW_lt_iff hξ hw hl (by simpa using hl), sum_mapIdx_set_set _ _ _ l i j hi hj hij,
    hy, hy']
  set Y := (2 : ℝ) ^ (-ξ * y) with hY
  set t := (2 : ℝ) ^ (-ξ * δ) with ht
  have hY0 : 0 < Y := Real.rpow_pos_of_pos two_pos _
  have ht0 : 0 < t := Real.rpow_pos_of_pos two_pos _
  have ht1 : t < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
    (mul_neg_of_neg_of_pos (neg_neg_of_pos hξ) hδ)
  have e1 : (2 : ℝ) ^ (-ξ * (y + δ)) = Y * t := by rw [mul_add, Real.rpow_add two_pos]
  have e2 : (2 : ℝ) ^ (-ξ * (y + 2 * δ)) = Y * (t * t) := by
    rw [show -ξ * (y + 2 * δ) = -ξ * y + (-ξ * δ + -ξ * δ) by ring, Real.rpow_add two_pos,
      Real.rpow_add two_pos]
  have e3 : (2 : ℝ) ^ (ξ * δ) = t⁻¹ := by
    rw [ht, ← Real.rpow_neg two_pos.le]; congr 1; ring
  simp only [wTerm]
  rw [e1, e2, e3, ← hY, ← div_eq_mul_inv, lt_div_iff₀ ht0]
  have key : w i * Y + w j * (Y * (t * t)) - (w i * (Y * t) + w j * (Y * t))
      = Y * (1 - t) * (w i - w j * t) := by ring
  have hc : 0 < Y * (1 - t) := mul_pos hY0 (by linarith)
  constructor
  · intro h
    by_contra hcon
    have := mul_nonpos_of_nonneg_of_nonpos hc.le (show w i - w j * t ≤ 0 by linarith)
    linarith
  · intro h
    have := mul_pos hc (show 0 < w i - w j * t by linarith)
    linarith

/-- **Proposition 14, last claim, for fleets of `n` robots**: the weighted aggregate satisfies
Inequality Aversion (sP6) in its unweighted form on the fleets of `n` robots iff their weights are
equal.

* `ξ`: the rate (implicit)
* `w`: the weights (implicit)
* `hξ`: `0 < ξ`
* `hw`: the weights are positive
* `n`: the number of robots

The result is: every transfer (`Transfer`) between `n` robots raises `fleetW ξ w` iff
`w_i = w_j` for all `i, j < n`. -/
theorem fleetW_sP6_iff (hξ : 0 < ξ) (hw : ∀ i, 0 < w i) (n : ℕ) :
    (∀ l l' : List ℝ, l.length = n → Transfer l l' → fleetW ξ w l < fleetW ξ w l') ↔
      ∀ i j, i < n → j < n → w i = w j := by
  constructor
  · intro H
    have key : ∀ i j, i < n → j < n → w j ≤ w i := by
      intro i j hi hj
      rcases eq_or_ne i j with rfl | hij
      · exact le_rfl
      by_contra hcon
      have hlt : w i < w j := not_le.1 hcon
      have hr : 1 < w j / w i := (one_lt_div (hw i)).2 hlt
      set δ := 1 / ξ * Real.logb 2 (w j / w i) with hδ
      have hδ0 : 0 < δ := mul_pos (one_div_pos.2 hξ) (Real.logb_pos one_lt_two hr)
      set l := (List.replicate n (0 : ℝ)).set j (2 * δ) with hl
      have hli : l.getD i 0 = 0 := by
        rw [hl, List.getD_eq_getElem?_getD, List.getElem?_set_ne hij.symm,
          ← List.getD_eq_getElem?_getD, List.getD_replicate _ hi]
      have hlj : l.getD j 0 = 0 + 2 * δ := by
        rw [hl, List.getD_eq_getElem?_getD, List.getElem?_set_self (by simpa using hj), zero_add]
        rfl
      have hlen : l.length = n := by rw [hl, List.length_set, List.length_replicate]
      have h := (fleetW_transfer_lt_iff hξ hw (by rw [hlen]; exact hi) (by rw [hlen]; exact hj)
        hij hδ0 hli hlj).1 (H l _ hlen ⟨i, j, δ, by rw [hlen]; exact hi, by rw [hlen]; exact hj,
          hδ0, by rw [hli, hlj]; linarith, by
            rw [hli, hlj, show 0 + 2 * δ - δ = 0 + δ by ring]⟩)
      rw [hδ, ← mul_assoc, mul_one_div_cancel hξ.ne', one_mul,
        Real.rpow_logb two_pos (by norm_num) (div_pos (hw j) (hw i)),
        mul_div_cancel₀ _ (hw i).ne'] at h
      exact lt_irrefl _ h
    exact fun i j hi hj => le_antisymm (key j i hj hi) (key i j hi hj)
  · rintro H l l' rfl ⟨i, j, δ, hi, hj, hδ, hle, rfl⟩
    have hij : i ≠ j := by rintro rfl; linarith
    have hl : l ≠ [] := by rintro rfl; simp at hi
    rw [fleetW_lt_iff hξ hw hl (by simpa using hl), sum_mapIdx_set_set _ _ _ l i j hi hj hij]
    have h := mul_lt_mul_of_pos_left
      (rpow_transfer_lt (-ξ) (neg_neg_of_pos hξ) _ _ δ hδ hle) (hw j)
    simp only [wTerm, H i j hi hj]
    linarith

/-- **Proposition 14, last claim**: a positive multiple of the weighted aggregate satisfies (sP6a)
on all reals iff all weights are equal.

* `Φ`: the fleet functional (implicit)
* `κ`: the factor (implicit)
* `ξ`: the rate (implicit)
* `w`: the weights (implicit)
* `hκ`, `hξ`: the factor and the rate are positive
* `hw`: the weights are positive
* `h`: `Φ l = κ · fleetW ξ w l` for non-empty `l`

The result is: `AxiomSP6a univ Φ ↔ ∀ i j, w i = w j`. -/
theorem axiomSP6a_weight_iff (hκ : 0 < κ) (hξ : 0 < ξ) (hw : ∀ i, 0 < w i)
    (h : ∀ l : List ℝ, l ≠ [] → Φ l = κ * fleetW ξ w l) :
    AxiomSP6a univ Φ ↔ ∀ i j, w i = w j := by
  have hne : ∀ l l' : List ℝ, Transfer l l' → l ≠ [] ∧ l' ≠ [] := by
    rintro l l' ⟨i, j, δ, hi, hj, hδ, hle, rfl⟩
    have hl : l ≠ [] := by rintro rfl; simp at hi
    exact ⟨hl, by simpa using hl⟩
  constructor
  · intro h6 i j
    refine (fleetW_sP6_iff hξ hw (max i j + 1)).1 (fun l l' _ ht => ?_) i j (by omega) (by omega)
    have := h6 l l' (valuesIn_univ _) (valuesIn_univ _) ht
    rw [h l (hne l l' ht).1, h l' (hne l l' ht).2] at this
    exact lt_of_mul_lt_mul_left this hκ.le
  · intro H l l' _ _ ht
    rw [h l (hne l l' ht).1, h l' (hne l l' ht).2]
    exact mul_lt_mul_of_pos_left
      ((fleetW_sP6_iff hξ hw l.length).2 (fun i j _ _ => H i j) l l' rfl ht) hκ

/-- **within the weighted form, anonymity says that the weights are equal**.

* `Φ`: the fleet functional (implicit)
* `κ`: the factor (implicit)
* `ξ`: the rate (implicit)
* `w`: the weights (implicit)
* `hκ`, `hξ`: the factor and the rate are positive
* `hw`: the weights are positive
* `h`: `Φ l = κ · fleetW ξ w l` for non-empty `l`

The result is: `AxiomSP1a univ Φ ↔ ∀ i j, w i = w j`. -/
theorem axiomSP1a_weight_iff (hκ : 0 < κ) (hξ : 0 < ξ) (hw : ∀ i, 0 < w i)
    (h : ∀ l : List ℝ, l ≠ [] → Φ l = κ * fleetW ξ w l) :
    AxiomSP1a univ Φ ↔ ∀ i j, w i = w j := by
  constructor
  · intro h1
    have key : ∀ i, w i = w 0 := by
      intro i
      have hL : 0 < (List.replicate (i + 1) (0 : ℝ)).length := by simp
      have hR : i < (List.replicate (i + 1) (0 : ℝ)).length := by simp
      have hp : ((List.replicate (i + 1) (0 : ℝ)).set 0 1).Perm
          ((List.replicate (i + 1) (0 : ℝ)).set i 1) := by
        have e : (List.replicate (i + 1) (0 : ℝ)).set i 1 = List.replicate i 0 ++ [1] := by
          rw [List.replicate_succ', List.set_append_right _ _ (by simp)]
          simp
        rw [e, List.replicate_succ, List.set_cons_zero]
        exact (List.perm_append_singleton _ _).symm
      have e := h1 _ _ (valuesIn_univ _) hp
      have hnl : ∀ k, (List.replicate (i + 1) (0 : ℝ)).set k 1 ≠ [] := fun k => by simp
      have hs : (((List.replicate (i + 1) (0 : ℝ)).set 0 1).mapIdx (wTerm ξ w)).sum
          = (((List.replicate (i + 1) (0 : ℝ)).set i 1).mapIdx (wTerm ξ w)).sum := by
        rw [h _ (hnl _), h _ (hnl _)] at e
        have e' := mul_left_cancel₀ hκ.ne' e
        exact le_antisymm
          (not_lt.1 fun hlt => absurd e' ((fleetW_lt_iff hξ hw (hnl _) (hnl _)).2 hlt).ne)
          (not_lt.1 fun hlt => absurd e' ((fleetW_lt_iff hξ hw (hnl _) (hnl _)).2 hlt).ne')
      rw [sum_mapIdx_set _ _ _ _ hL, sum_mapIdx_set _ _ _ _ hR, List.getD_replicate _ (by omega),
        List.getD_replicate _ (by omega)] at hs
      simp only [wTerm, mul_zero, Real.rpow_zero, mul_one] at hs
      have ht : (2 : ℝ) ^ (-ξ) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hξ)
      have : (w i - w 0) * (1 - (2 : ℝ) ^ (-ξ)) = 0 := by linear_combination hs
      rcases mul_eq_zero.1 this with e0 | e0
      · linarith
      · linarith
    exact fun i j => (key i).trans (key j).symm
  · intro H
    refine SepForm.sP1a (D := univ) (G := fun _ t => κ * (-(1 / ξ) * Real.logb 2 t))
      (f := fun v => w 0 * (2 : ℝ) ^ (-ξ * v)) fun l hne _ => ?_
    rw [h l hne, fleetW]
    simp only [H _ 0]

/-! ### Limited trade-off -/

/-- **(sP7a) for the weighted aggregate**: the axiom asks for one loss, from `x₂` to `x₁`, that no
other robot can make up, the same for all fleets; it holds iff the ratios of the weights are
bounded.  So with infinitely many robots (sP7a) restricts the weights.

* `Φ`: the fleet functional (implicit)
* `κ`: the factor (implicit)
* `ξ`: the rate (implicit)
* `w`: the weights (implicit)
* `hκ`, `hξ`: the factor and the rate are positive
* `hw`: the weights are positive
* `h`: `Φ l = κ · fleetW ξ w l` for non-empty `l`

The result is: `AxiomSP7a univ Φ ↔ ∃ M, ∀ i j, w j ≤ M · w i`. -/
theorem axiomSP7a_weight_iff (hκ : 0 < κ) (hξ : 0 < ξ) (hw : ∀ i, 0 < w i)
    (h : ∀ l : List ℝ, l ≠ [] → Φ l = κ * fleetW ξ w l) :
    AxiomSP7a univ Φ ↔ ∃ M : ℝ, ∀ i j, w j ≤ M * w i := by
  constructor
  · rintro ⟨x₁, -, x₂, -, h12, H⟩
    refine ⟨(2 : ℝ) ^ (ξ * (x₂ - x₁)), fun i j => ?_⟩
    have hpos : ∀ v : ℝ, 0 < (2 : ℝ) ^ (-ξ * v) := fun v => Real.rpow_pos_of_pos two_pos _
    have hx : (2 : ℝ) ^ (-ξ * x₁) = (2 : ℝ) ^ (ξ * (x₂ - x₁)) * (2 : ℝ) ^ (-ξ * x₂) := by
      rw [← Real.rpow_add two_pos]; congr 1; ring
    have h1M : 1 < (2 : ℝ) ^ (ξ * (x₂ - x₁)) :=
      Real.one_lt_rpow one_lt_two (mul_pos hξ (sub_pos.2 h12))
    rcases eq_or_ne i j with rfl | hij
    · nlinarith [hw i]
    have hle : ∀ x₃, x₂ < x₃ →
        wTerm ξ w j x₂ ≤ wTerm ξ w i x₁ - wTerm ξ w i x₂ + wTerm ξ w j x₃ := by
      intro x₃ hx₃
      set l := List.replicate (max i j + 1) x₂ with hl
      have hi : i < l.length := by rw [hl, List.length_replicate]; omega
      have hj : j < l.length := by rw [hl, List.length_replicate]; omega
      have hne : l ≠ [] := by rintro e; rw [e] at hi; simp at hi
      have hgi : l.getD i 0 = x₂ := List.getD_replicate _ (by omega)
      have hgj : l.getD j 0 = x₂ := List.getD_replicate _ (by omega)
      have := H x₃ (mem_univ _) hx₃ l i j (valuesIn_univ _) hi hj hij hgi hgj
      rw [h l hne, h _ (by simpa using hne), not_lt, mul_le_mul_iff_right₀ hκ, ← not_lt,
        fleetW_lt_iff hξ hw hne (by simpa using hne), sum_mapIdx_set_set _ _ _ l i j hi hj hij,
        hgi, hgj] at this
      linarith [not_lt.1 this]
    have hlim : Filter.Tendsto (fun x₃ => wTerm ξ w i x₁ - wTerm ξ w i x₂ + wTerm ξ w j x₃)
        Filter.atTop (nhds (wTerm ξ w i x₁ - wTerm ξ w i x₂ + w j * 0)) :=
      (((tendsto_rpow_atBot_of_base_gt_one 2 one_lt_two).comp
        (Filter.tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hξ))).const_mul (w j)).const_add _
    have hge := ge_of_tendsto hlim ((Filter.eventually_gt_atTop x₂).mono hle)
    simp only [wTerm, mul_zero, add_zero] at hge
    have h2 : w j * (2 : ℝ) ^ (-ξ * x₂)
        ≤ (2 : ℝ) ^ (ξ * (x₂ - x₁)) * w i * (2 : ℝ) ^ (-ξ * x₂) := by
      have := mul_pos (hw i) (hpos x₂)
      rw [hx] at hge
      linarith
    exact le_of_mul_le_mul_right h2 (hpos x₂)
  · rintro ⟨M, hM⟩
    have hM1 : 1 ≤ M := by
      have := hM 0 0
      by_contra hcon
      nlinarith [hw 0, not_le.1 hcon]
    have hsep : SepForm univ Φ (fun _ t => κ * (-(1 / ξ) * Real.logb 2 t)) (wTerm ξ w) :=
      fun l hne _ => h l hne
    have hx : (2 : ℝ) ^ (-ξ * (1 / ξ * Real.logb 2 (1 + M))) = (1 + M)⁻¹ := by
      rw [show -ξ * (1 / ξ * Real.logb 2 (1 + M)) = -Real.logb 2 (1 + M) by field_simp,
        Real.rpow_neg two_pos.le, Real.rpow_logb two_pos (by norm_num) (by linarith)]
    refine hsep.sP7a (S := Ioi 0) (x₁ := 0) (x₂ := 1 / ξ * Real.logb 2 (1 + M))
      (fun l hne _ => wSum_pos hw hne) (fun n _ s hs t _ hst => ?_) (mem_univ _) (mem_univ _)
      (mul_pos (one_div_pos.2 hξ) (Real.logb_pos one_lt_two (by linarith))) (fun i j => ?_)
      fun i x _ => (wTerm_pos hw i x).le
    · have := mul_lt_mul_of_neg_left (Real.logb_lt_logb one_lt_two (mem_Ioi.1 hs) hst)
        (neg_neg_of_pos (one_div_pos.2 hξ))
      exact mul_lt_mul_of_pos_left this hκ
    · simp only [wTerm, hx, mul_zero, Real.rpow_zero, mul_one]
      rw [← add_mul, ← div_eq_mul_inv, div_le_iff₀ (by linarith)]
      linarith [hM i j]

end Steerability

end SafeAgents

import SafeAgents.Steer.StrategicFleetNec
import SafeAgents.Steer.StrategicFleetSep

/-!
# The characterisation of the fleet aggregate F (plan task 4.5, part (A); question C14)

Over ℝ, for fleet functionals on lists of arbitrary reals, with the axioms of
`StrategicFleetAxioms.lean`:

* **The form satisfies the axioms** (sufficiency in the sense of decision 15 of the plan):
  `axioms_of_fleetSumForm` and `axiomSP7a_of_fleetSumForm` for F, `axioms_of_fleetMeanForm` and
  `axiomSP7a_of_fleetMeanForm` for the mean form; both from `expForm_axioms`.
* **The characterisation of F** (`fleetSumForm_iff`): a functional is a positive multiple of
  `fleet ξ` for some `ξ > 0` iff it satisfies (sP1a), the monotonicity part of (sP2a), (sP3a),
  (sP4b), (sP5n) and (sP8).  With all axioms of the note, `fleetSumForm_iff_all`; with the unit
  `Φ [1] = 1`, `fleet_iff`; the two parameters are determined by `Φ` (`fleetSumForm_unique`).
* **The characterisation of the mean form** (`fleetMeanForm_iff`), under the reading (sP1b) of
  anonymity: (sP4b) falls away, and one of (sP6a) and (sP7a) is needed.

**Not in Lean yet.**  The count-level form over an ordered field.

**Independence** of the six axioms of `fleetSumForm_iff` (`sixAxioms_independent`,
`Trial/Steer/StrategicFleetIndep.lean`); a functional that violates only the axiom named:

* (sP1a): `−log₂(2^(−v₀) + 2 ∑_{i>0} 2^(−v_i))`, by the lists `[0, 1]` and `[1, 0]`;
* monotonicity: `Φ = 0`;
* (sP3a): `(fleet 1 + fleet 2)/2`, by `[z, −3, 1, 1]` and `[z, −2, −2, −1]` with `z = 0` and
  `z = −5`;
* (sP4b): `fleetMean 1`;
* (sP5n): `h⁻¹(∑ h(v))` with `h v = 2^(−v) + 2^(−2v)`, by `[2, 2, 2]`, `[1, 4, 4]` and `d = −3`;
* (sP8): `fleet 1 + 1`.
-/

namespace SafeAgents

namespace Steerability

open Set

variable {D : Set ℝ} {Φ : List ℝ → ℝ}

/-! ### Functionals of the form `−(κ/ξ) log₂(∑ 2^(−ξ v) / N_n) + c` -/

/-- **The axioms that every functional `κ (−(1/ξ) log₂(∑ 2^(−ξ v) / N_n)) + c` satisfies**, for
any positive numbers `N_n` that depend only on the number `n` of robots.

* `D`: the set of values that a robot's steerability can take (implicit)
* `Φ`: the fleet functional (implicit)
* `κ`, `ξ`, `c`: the factor, the rate and the constant (implicit)
* `N`: the divisor for each number of robots (implicit)
* `hκ`: `0 < κ`
* `hξ`: `0 < ξ`
* `hN`: `0 < N n` for `n > 0`
* `h`: the form of `Φ` on the non-empty lists with values in `D`

The result is that `Φ` is separable, (sP1a), (sP2a), (sP3a), (sP5e), (sP6a), and (sP7a) if `D` has
two values `x₁`, `x₂` with `x₁ + 1/ξ ≤ x₂`. -/
theorem expForm_axioms {κ ξ c : ℝ} {N : ℕ → ℝ} (hκ : 0 < κ) (hξ : 0 < ξ)
    (hN : ∀ n, 0 < n → 0 < N n)
    (h : ∀ l : List ℝ, l ≠ [] → ValuesIn D l → Φ l
      = κ * (-(1 / ξ) * Real.logb 2 ((l.map fun v => (2 : ℝ) ^ (-ξ * v)).sum / N l.length)) + c) :
    SepForm D Φ (fun n t => κ * (-(1 / ξ) * Real.logb 2 (t / N n)) + c)
      (fun _ v => (2 : ℝ) ^ (-ξ * v)) ∧
    AxiomSP1a D Φ ∧ AxiomSP2a D Φ ∧ AxiomSP3a D Φ ∧ AxiomSP5e D Φ ∧ AxiomSP6a D Φ ∧
    ((∃ x₁ ∈ D, ∃ x₂ ∈ D, x₁ + 1 / ξ ≤ x₂) → AxiomSP7a D Φ) := by
  have hsep : SepForm D Φ (fun n t => κ * (-(1 / ξ) * Real.logb 2 (t / N n)) + c)
      (fun _ v => (2 : ℝ) ^ (-ξ * v)) := fun l hne hl => by rw [h l hne hl, mapIdx_const]
  have hpos : ∀ v : ℝ, 0 < (2 : ℝ) ^ (-ξ * v) := fun v => Real.rpow_pos_of_pos two_pos _
  have hsum : ∀ l : List ℝ, l ≠ [] → 0 < (l.map fun v => (2 : ℝ) ^ (-ξ * v)).sum := by
    intro l hne
    have := sum_exp_pos ξ hne
    simpa only [neg_mul] using this
  have hS : ∀ l : List ℝ, l ≠ [] → ValuesIn D l →
      (l.mapIdx fun _ v => (2 : ℝ) ^ (-ξ * v)).sum ∈ Ioi (0 : ℝ) := fun l hne _ => by
    rw [mapIdx_const]; exact hsum l hne
  have hG : ∀ n, 0 < n →
      StrictAntiOn (fun t => κ * (-(1 / ξ) * Real.logb 2 (t / N n)) + c) (Ioi (0 : ℝ)) := by
    intro n hn s hs t _ hst
    have hlog := Real.logb_lt_logb one_lt_two (div_pos (mem_Ioi.1 hs) (hN n hn))
      ((div_lt_div_iff_of_pos_right (hN n hn)).2 hst)
    have := mul_lt_mul_of_neg_left hlog (neg_neg_of_pos (one_div_pos.2 hξ))
    exact add_lt_add_left (mul_lt_mul_of_pos_left this hκ) c
  refine ⟨hsep, hsep.sP1a, ⟨hsep.increasing hS (fun _ x _ y _ hxy => ?_) hG,
    hsep.continuous hS (fun _ => ?_) fun n hn => ?_⟩, hsep.sP3a hS hG, ?_, ?_, ?_⟩
  · exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two
      (mul_lt_mul_of_neg_left hxy (neg_neg_of_pos hξ))
  · exact (Real.continuous_const_rpow two_ne_zero |>.comp
      (continuous_const.mul continuous_id)).continuousOn
  · refine ContinuousOn.add (continuousOn_const.mul (continuousOn_const.mul ?_)) continuousOn_const
    exact (continuousOn_id.div_const _).logb fun t ht =>
      (div_pos (mem_Ioi.1 ht) (hN n hn)).ne'
  · refine sP5e_of_shift (κ := κ) fun l hne hl d hld => ?_
    have hS' := div_pos (hsum l hne) (hN _ (List.length_pos_iff.2 hne))
    have e := sum_exp_shift ξ d l
    simp only [← neg_mul] at e
    rw [h l hne hl, h _ (by simpa using hne) hld, e, List.length_map, mul_div_assoc,
      Real.logb_mul (hpos d).ne' hS'.ne', Real.logb_rpow two_pos (by norm_num)]
    field_simp
    ring
  · exact hsep.sP6a hS hG fun _ _ _ u _ v _ δ hδ hle =>
      rpow_transfer_lt (-ξ) (neg_neg_of_pos hξ) u v δ hδ hle
  · rintro ⟨x₁, h₁, x₂, h₂, h12⟩
    refine hsep.sP7a hS hG h₁ h₂ (by linarith [one_div_pos.2 hξ]) (fun _ _ => ?_)
      fun _ x _ => (hpos x).le
    have e : (2 : ℝ) ^ (-ξ * x₂) + (2 : ℝ) ^ (-ξ * x₂) = (2 : ℝ) ^ (1 + -ξ * x₂) := by
      rw [Real.rpow_add two_pos, Real.rpow_one]; ring
    rw [e]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have := mul_le_mul_of_nonneg_left h12 hξ.le
    rw [mul_add, mul_one_div_cancel hξ.ne'] at this
    linarith

/-! ### The aggregate F -/

/-- the sum form in the shape of `expForm_axioms`.

* `l`: a list of numbers
* `D`: the set of values (implicit)
* `Φ`: the fleet functional (implicit)
* `κ`, `ξ`: the two parameters (implicit)
* `h`: `Φ l = κ · fleet ξ l` on the non-empty lists with values in `D`

The result is that form with `N_n = 1` and `c = 0`. -/
theorem fleetSumForm_expForm {κ ξ : ℝ}
    (h : ∀ l : List ℝ, l ≠ [] → ValuesIn D l → Φ l = κ * fleet ξ l) :
    ∀ l : List ℝ, l ≠ [] → ValuesIn D l → Φ l
      = κ * (-(1 / ξ) * Real.logb 2 ((l.map fun v => (2 : ℝ) ^ (-ξ * v)).sum / 1)) + 0 :=
  fun l hne hl => by rw [h l hne hl, fleet, div_one, add_zero]

/-- **F satisfies the axioms** (sufficiency in the sense of decision 15, over ℝ): a positive
multiple of `fleet ξ`, `ξ > 0`, satisfies (sP1a), (sP2a), (sP3a), (sP4b), (sP5e), (sP6a) and
(sP8), for any set `D` of values.

* `D`: the set of values that a robot's steerability can take (implicit)
* `Φ`: the fleet functional (implicit)
* `h`: `Φ` has the sum form on `D`

The result is the conjunction of these axioms. -/
theorem axioms_of_fleetSumForm (h : FleetSumForm D Φ) :
    AxiomSP1a D Φ ∧ AxiomSP2a D Φ ∧ AxiomSP3a D Φ ∧ AxiomSP4b D Φ ∧ AxiomSP5e D Φ ∧
      AxiomSP6a D Φ ∧ AxiomSP8 D Φ := by
  obtain ⟨κ, ξ, hκ, hξ, h⟩ := h
  obtain ⟨hsep, h1, h2, h3, h5, h6, -⟩ :=
    expForm_axioms (N := fun _ => 1) hκ hξ (fun _ _ => one_pos) (fleetSumForm_expForm h)
  refine ⟨h1, h2, h3, ?_, h5, h6, hsep.sP8 fun x _ y _ _ => ?_⟩
  · refine hsep.sP4b (S := Ioi 0) (fun l hne _ => ?_)
      (lim_of_tendsto ?_ (fun _ x _ => ?_) fun _ => ?_)
    · rw [mapIdx_const]
      simpa only [neg_mul, mem_Ioi] using sum_exp_pos ξ hne
    · refine ContinuousOn.add (continuousOn_const.mul (continuousOn_const.mul ?_))
        continuousOn_const
      exact (continuousOn_id.div_const _).logb fun t ht => (div_pos (mem_Ioi.1 ht) one_pos).ne'
    · exact (Real.rpow_pos_of_pos two_pos _).le
    · exact (tendsto_rpow_atBot_of_base_gt_one 2 one_lt_two).comp
        (Filter.tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hξ))
  · simp only [div_one, add_zero, Real.logb_rpow two_pos (by norm_num : (2 : ℝ) ≠ 1)]
    ring

/-- **F satisfies (sP7a)** on all reals: with `x₂ = x₁ + 1/ξ` the loss of one robot outweighs any
gain of the other.

* `Φ`: the fleet functional (implicit)
* `h`: `Φ` has the sum form on all reals

The result is `AxiomSP7a univ Φ`. -/
theorem axiomSP7a_of_fleetSumForm (h : FleetSumForm univ Φ) : AxiomSP7a univ Φ := by
  obtain ⟨κ, ξ, hκ, hξ, h⟩ := h
  exact (expForm_axioms (N := fun _ => 1) hκ hξ (fun _ _ => one_pos)
    (fleetSumForm_expForm h)).2.2.2.2.2.2 ⟨0, mem_univ _, 1 / ξ, mem_univ _, by rw [zero_add]⟩

/-- **The characterisation of the fleet aggregate F** (question C14; the note's equation (5) and
Observation 1; decision 15): a fleet functional on lists of arbitrary reals is a positive multiple
of `fleet ξ`, for some `ξ > 0`, iff it satisfies (sP1a) anonymity, monotonicity (part of (sP2a)),
(sP3a) independence, (sP4b) weakest-link focus, (sP5n) delay invariance for fleets of one size and
(sP8) additivity for a single robot.  The axiom (sP0) is the type.  Status of the equivalence
[proved in Lean, standard axioms only]; that each of the six axioms is needed is
`sixAxioms_independent` in `Trial/Steer/StrategicFleetIndep.lean`.

* `Φ`: the fleet functional (implicit)

The result is that equivalence. -/
theorem fleetSumForm_iff :
    FleetSumForm univ Φ ↔ AxiomSP1a univ Φ ∧ SPIncreasing univ Φ ∧ AxiomSP3a univ Φ ∧
      AxiomSP4b univ Φ ∧ AxiomSP5n univ Φ ∧ AxiomSP8 univ Φ := by
  constructor
  · intro h
    obtain ⟨h1, h2, h3, h4, h5, -, h8⟩ := axioms_of_fleetSumForm h
    exact ⟨h1, h2.1, h3, h4, h5.sP5n, h8⟩
  · rintro ⟨h1, h2, h3, h4, h5, h8⟩
    exact fleetSumForm_of_axioms h1 h2 h3 h4 h5 h8

/-- **The characterisation of F with all axioms of the note**: the sum form is equivalent to
(sP1a), (sP2a), (sP3a), (sP4b), (sP5e), (sP6a), (sP7a) and (sP8) together.  So (sP6), (sP7) and the
continuity part of (sP2) follow from the other axioms.

* `Φ`: the fleet functional (implicit)

The result is that equivalence. -/
theorem fleetSumForm_iff_all :
    FleetSumForm univ Φ ↔ AxiomSP1a univ Φ ∧ AxiomSP2a univ Φ ∧ AxiomSP3a univ Φ ∧
      AxiomSP4b univ Φ ∧ AxiomSP5e univ Φ ∧ AxiomSP6a univ Φ ∧ AxiomSP7a univ Φ ∧
      AxiomSP8 univ Φ := by
  constructor
  · intro h
    obtain ⟨h1, h2, h3, h4, h5, h6, h8⟩ := axioms_of_fleetSumForm h
    exact ⟨h1, h2, h3, h4, h5, h6, axiomSP7a_of_fleetSumForm h, h8⟩
  · rintro ⟨h1, h2, h3, h4, h5, -, -, h8⟩
    exact fleetSumForm_of_axioms h1 h2.1 h3 h4 h5.sP5n h8

/-- the aggregate of a single robot is its value.

* `ξ`: the rate
* `hξ`: `ξ ≠ 0`
* `x`: the value

The result is `fleet ξ [x] = x`. -/
theorem fleet_singleton {ξ : ℝ} (hξ : ξ ≠ 0) (x : ℝ) : fleet ξ [x] = x := by
  rw [fleet, List.map_singleton, List.sum_singleton, Real.logb_rpow two_pos (by norm_num)]
  field_simp

/-- the aggregate of two robots of steerability 0.

* `ξ`: the rate

The result is `fleet ξ [0, 0] = −1/ξ`. -/
theorem fleet_zero_zero (ξ : ℝ) : fleet ξ [0, 0] = -(1 / ξ) := by
  rw [fleet]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, mul_zero, Real.rpow_zero,
    add_zero]
  rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.logb_self_eq_one one_lt_two, mul_one]

/-- **The characterisation of F with the unit fixed**: if in addition a single robot of
steerability 1 has the aggregate 1, the functional is `fleet ξ` itself.  "The free scale is set to
1/ξ′", as the note says after its equation (5).

* `Φ`: the fleet functional (implicit)

The result is that equivalence. -/
theorem fleet_iff :
    (∃ ξ : ℝ, 0 < ξ ∧ ∀ l : List ℝ, l ≠ [] → Φ l = fleet ξ l) ↔
      (AxiomSP1a univ Φ ∧ SPIncreasing univ Φ ∧ AxiomSP3a univ Φ ∧ AxiomSP4b univ Φ ∧
        AxiomSP5n univ Φ ∧ AxiomSP8 univ Φ) ∧ Φ [1] = 1 := by
  rw [← fleetSumForm_iff]
  constructor
  · rintro ⟨ξ, hξ, h⟩
    exact ⟨⟨1, ξ, one_pos, hξ, fun l hne _ => by rw [h l hne, one_mul]⟩,
      by rw [h _ (List.cons_ne_nil _ _), fleet_singleton hξ.ne']⟩
  · rintro ⟨⟨κ, ξ, _, hξ, h⟩, h1⟩
    have hκ : κ = 1 := by
      rw [h _ (List.cons_ne_nil _ _) (valuesIn_univ _), fleet_singleton hξ.ne', mul_one] at h1
      exact h1
    exact ⟨ξ, hξ, fun l hne => by rw [h l hne (valuesIn_univ _), hκ, one_mul]⟩

/-- **The two parameters are determined by the functional**: `κ = Φ [1]` and `κ/ξ = −Φ [0, 0]`.

* `Φ`: the fleet functional (implicit)
* `κ`, `ξ`, `κ'`, `ξ'`: two pairs of parameters (implicit)
* `hξ`, `hκ`, `hξ'`: `0 < ξ`, `0 < κ`, `0 < ξ'`
* `h`, `h'`: `Φ` is `κ · fleet ξ` and `κ' · fleet ξ'` on the non-empty lists

The result is `κ = κ'` and `ξ = ξ'`. -/
theorem fleetSumForm_unique {κ ξ κ' ξ' : ℝ} (hκ : 0 < κ) (hξ : 0 < ξ) (hξ' : 0 < ξ')
    (h : ∀ l : List ℝ, l ≠ [] → Φ l = κ * fleet ξ l)
    (h' : ∀ l : List ℝ, l ≠ [] → Φ l = κ' * fleet ξ' l) : κ = κ' ∧ ξ = ξ' := by
  have e₁ := (h [1] (List.cons_ne_nil _ _)).symm.trans (h' [1] (List.cons_ne_nil _ _))
  rw [fleet_singleton hξ.ne', fleet_singleton hξ'.ne', mul_one, mul_one] at e₁
  have e₂ := (h [0, 0] (List.cons_ne_nil _ _)).symm.trans (h' [0, 0] (List.cons_ne_nil _ _))
  rw [fleet_zero_zero, fleet_zero_zero, ← e₁] at e₂
  refine ⟨e₁, ?_⟩
  have e₃ := neg_inj.1 (mul_left_cancel₀ hκ.ne' e₂)
  rw [one_div, one_div] at e₃
  exact inv_injective e₃

/-! ### The mean form -/

/-- **The mean form satisfies the axioms** (sufficiency in the sense of decision 15, over ℝ): a
positive multiple of `fleetMean ξ`, `ξ > 0`, satisfies (sP1b), (sP2a), (sP3a), (sP5e), (sP6a) and
(sP8), for any set `D` of values.

* `D`: the set of values that a robot's steerability can take (implicit)
* `Φ`: the fleet functional (implicit)
* `h`: `Φ` has the mean form on `D`

The result is the conjunction of these axioms. -/
theorem axioms_of_fleetMeanForm (h : FleetMeanForm D Φ) :
    AxiomSP1b D Φ ∧ AxiomSP2a D Φ ∧ AxiomSP3a D Φ ∧ AxiomSP5e D Φ ∧ AxiomSP6a D Φ ∧
      AxiomSP8 D Φ := by
  obtain ⟨κ, ξ, hκ, hξ, h⟩ := h
  obtain ⟨hsep, -, h2, h3, h5, h6, -⟩ :=
    expForm_axioms (D := D) (Φ := Φ) (c := 0) (N := fun n => (n : ℝ)) hκ hξ
      (fun n hn => by exact_mod_cast hn) fun l hne hl => by rw [h l hne hl, fleetMean, add_zero]
  refine ⟨fun l l' hne hne' hl hl' e => ?_, h2, h3, h5, h6, hsep.sP8 fun x _ y _ _ => ?_⟩
  · have hsum := congrArg (fun m : Multiset ℝ => (m.map fun v => (2 : ℝ) ^ (-ξ * v)).sum) e
    simp only [Multiset.map_nsmul, Multiset.sum_nsmul, Multiset.map_coe, Multiset.sum_coe,
      nsmul_eq_mul] at hsum
    have hn : (0 : ℝ) < l.length := by exact_mod_cast List.length_pos_iff.2 hne
    have hn' : (0 : ℝ) < l'.length := by exact_mod_cast List.length_pos_iff.2 hne'
    rw [h l hne hl, h l' hne' hl', fleetMean, fleetMean, (div_eq_div_iff hn.ne' hn'.ne').2 (by
      rw [mul_comm, hsum, mul_comm])]
  · simp only [Nat.cast_one, div_one, add_zero,
      Real.logb_rpow two_pos (by norm_num : (2 : ℝ) ≠ 1)]
    ring

/-- **The mean form satisfies (sP7a)** on all reals.

* `Φ`: the fleet functional (implicit)
* `h`: `Φ` has the mean form on all reals

The result is `AxiomSP7a univ Φ`. -/
theorem axiomSP7a_of_fleetMeanForm (h : FleetMeanForm univ Φ) : AxiomSP7a univ Φ := by
  obtain ⟨κ, ξ, hκ, hξ, h⟩ := h
  exact (expForm_axioms (D := univ) (Φ := Φ) (c := 0) (N := fun n => (n : ℝ)) hκ hξ
    (fun n hn => by exact_mod_cast hn)
    fun l hne hl => by rw [h l hne hl, fleetMean, add_zero]).2.2.2.2.2.2
      ⟨0, mem_univ _, 1 / ξ, mem_univ _, by rw [zero_add]⟩

/-- **The characterisation of the mean form** (renames that of `PPLogMeanForm`; decision 15): a
fleet functional on lists of arbitrary reals is a positive multiple of `fleetMean ξ`, for some
`ξ > 0`, iff it satisfies (sP1b), monotonicity (part of (sP2a)), (sP3a), (sP5n), one of (sP6a) and
(sP7a), and (sP8).  Status [proved in Lean, standard axioms only].

* `Φ`: the fleet functional (implicit)

The result is that equivalence. -/
theorem fleetMeanForm_iff :
    FleetMeanForm univ Φ ↔ AxiomSP1b univ Φ ∧ SPIncreasing univ Φ ∧ AxiomSP3a univ Φ ∧
      AxiomSP5n univ Φ ∧ (AxiomSP6a univ Φ ∨ AxiomSP7a univ Φ) ∧ AxiomSP8 univ Φ := by
  constructor
  · intro h
    obtain ⟨h1, h2, h3, h5, h6, h8⟩ := axioms_of_fleetMeanForm h
    exact ⟨h1, h2.1, h3, h5.sP5n, Or.inl h6, h8⟩
  · rintro ⟨h1, h2, h3, h5, h67, h8⟩
    exact fleetMeanForm_of_axioms h1 h2 h3 h5 h67 h8

end Steerability

end SafeAgents

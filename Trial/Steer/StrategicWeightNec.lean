import Trial.Steer.StrategicWeightSize

/-!
# The fleet axioms without anonymity give the weighted aggregate (plan task 4.5, part (A))

Proposition 14 of the steerability note: without (sP1), the axioms give
`F = −(1/ξ′) log₂ ∑_r w_r 2^(−ξ′ S_r)` with one weight `w_r > 0` for each robot.  Here the robot is
the place in the list, the values are arbitrary reals, and the functional is defined for fleets of
every size.  `SafeAgents/Steer/StrategicWeight.lean` has the form, the converse direction and the
statement on (sP6).

* **The axioms imply the form** (`fleetWeightForm_of_axioms`) and characterise it
  (`fleetWeightForm_iff`): monotonicity, (sP3a), (sP4b), (sP5n) and `AxiomSP8off`, the additivity
  for a single robot up to a constant.  Of the axioms that the note assumes, continuity and (sP7)
  are not needed.
* **(sP8) as stated** fixes the weight of the robot that the axiom speaks of: it is 1
  (`fleetWeightForm_sP8_iff`).  In lists this is the first robot, because a fleet of one robot is a
  list of length 1.
* **The parameters are determined by the functional** (`fleetWeightForm_unique`).
* **Anonymity is redundant** if (sP6a) is assumed (`fleetSumForm_iff_sP6a`): the characterisation of
  F holds with (sP6a) in place of (sP1a).

Status [proved in Lean, standard axioms only].
-/

namespace SafeAgents

namespace Steerability

open Set

variable {Φ : List ℝ → ℝ} {ξ ξ' : ℝ} {w w' : ℕ → ℝ}

/-! ### Down to smaller fleets -/

/-- **(sP4b) carries an equation down to the fleet without its last robot**: two functionals with
(sP4b) that agree on `l` with any robot added agree on `l`.

* `Φ`, `Ψ`: the two functionals (implicit)
* `h`, `h'`: they satisfy (sP4b)
* `l`: the fleet (implicit)
* `hl`: it is not empty
* `heq`: the functionals agree on `l ++ [x]` for every `x`

The result is `Φ l = Ψ l`. -/
theorem eq_of_sP4b_append {Ψ : List ℝ → ℝ} (h : AxiomSP4b univ Φ) (h' : AxiomSP4b univ Ψ)
    {l : List ℝ} (hl : l ≠ []) (heq : ∀ x, Φ (l ++ [x]) = Ψ (l ++ [x])) : Φ l = Ψ l := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨B, hB⟩ := h l hl (valuesIn_univ _) (ε / 2) (half_pos hε)
  obtain ⟨B', hB'⟩ := h' l hl (valuesIn_univ _) (ε / 2) (half_pos hε)
  have a := hB (max B B' + 1) (mem_univ _) (by linarith [le_max_left B B'])
  have b := hB' (max B B' + 1) (mem_univ _) (by linarith [le_max_right B B'])
  rw [heq] at a
  rw [abs_lt] at a b
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [a.1, a.2, b.1, b.2]

/-- **The weighted form up to a size `N ≥ 3`**: with the hypotheses of `weight_of_size`, one rate
and one sequence of weights serve all non-empty lists of length at most `N`.

* `Φ`: the fleet functional (implicit)
* `h2`: monotonicity
* `h3`: (sP3a)
* `h4`: (sP4b)
* `κ`, `hκ`: the factor of the shift law, `0 < κ` (`κ` implicit)
* `hsh`: the shift law `Φ (l + d) = Φ l + κ d` for non-empty lists
* `N`, `hN`: the size, `3 ≤ N` (`N` implicit)

The result is the existence of the rate and the weights. -/
theorem weight_upto_size (h2 : SPIncreasing univ Φ) (h3 : AxiomSP3a univ Φ)
    (h4 : AxiomSP4b univ Φ) {κ : ℝ} (hκ : 0 < κ)
    (hsh : ∀ l : List ℝ, l ≠ [] → ∀ d : ℝ, Φ (l.map (· + d)) = Φ l + κ * d) {N : ℕ}
    (hN : 3 ≤ N) :
    ∃ (ξ : ℝ) (w : ℕ → ℝ), 0 < ξ ∧ (∀ i, 0 < w i) ∧
      ∀ l : List ℝ, l ≠ [] → l.length ≤ N → Φ l = κ * fleetW ξ w l := by
  obtain ⟨ξ, w, hξ, hw, h⟩ := weight_of_size h2 h3 h4 hκ hsh hN
  refine ⟨ξ, w, hξ, hw, ?_⟩
  obtain ⟨-, -, h4', -, -⟩ := axioms_of_fleetWeightForm (D := univ)
    (Φ := fun l => κ * fleetW ξ w l) ⟨κ, ξ, w, hκ, hξ, hw, fun _ _ _ => rfl⟩
  have down : ∀ (k : ℕ) (l : List ℝ), l ≠ [] → l.length + k = N → Φ l = κ * fleetW ξ w l := by
    intro k
    induction k with
    | zero => exact fun l _ hk => h l hk
    | succ k ih =>
      intro l hl hk
      exact eq_of_sP4b_append (Ψ := fun l => κ * fleetW ξ w l) h4 h4' hl
        fun x => ih _ (by simp) (by rw [List.length_append, List.length_singleton]; omega)
  exact fun l hl hlen => down (N - l.length) l hl (by omega)

/-! ### The parameters are determined -/

/-- only the weights of the robots in the fleet matter.

* `ξ`: the rate (implicit)
* `w`, `w'`: two sequences of weights (implicit)
* `l`: the fleet (implicit)
* `h`: the weights agree at the places of `l`

The result is `fleetW ξ w l = fleetW ξ w' l`. -/
theorem fleetW_congr {l : List ℝ} (h : ∀ i, i < l.length → w i = w' i) :
    fleetW ξ w l = fleetW ξ w' l := by
  have e : (l.mapIdx fun i v => w i * (2 : ℝ) ^ (-ξ * v))
      = l.mapIdx fun i v => w' i * (2 : ℝ) ^ (-ξ * v) := by
    refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
    rw [List.getElem_mapIdx, List.getElem_mapIdx, h i (by simpa using h₁)]
  rw [fleetW, fleetW, e]

/-- the second robot alone, as the limit for a very steerable first robot.

* `ξ`, `w`: the rate and the weights (implicit)
* `hξ`: `0 < ξ`
* `hw`: the weights are positive

The result: `fleetW ξ w [x, 0]` tends to `−(1/ξ) log₂ w₁` for `x → ∞`. -/
theorem tendsto_fleetW_first (hξ : 0 < ξ) (hw : ∀ i, 0 < w i) :
    Filter.Tendsto (fun x : ℝ => fleetW ξ w [x, 0]) Filter.atTop
      (nhds (-(1 / ξ) * Real.logb 2 (w 1))) := by
  have e : (fun x : ℝ => fleetW ξ w [x, 0])
      = fun x => -(1 / ξ) * Real.logb 2 (w 0 * (2 : ℝ) ^ (-ξ * x) + w 1) := by
    funext x
    simp [fleetW]
  have h := (((tendsto_rpow_atBot_of_base_gt_one 2 one_lt_two).comp
    (Filter.tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hξ))).const_mul (w 0)).add_const
      (w 1)
  rw [mul_zero, zero_add] at h
  rw [e]
  exact (h.logb (hw 1).ne').const_mul _

/-- two robots, each with the value that its weight counts as 0.

* `ξ`, `w`: the rate and the weights (implicit)
* `hξ`: `0 < ξ`
* `hw`: the weights are positive

The result is `fleetW ξ w [ω₀, ω₁] = −1/ξ` for `ω_i = (1/ξ) log₂ w_i`. -/
theorem fleetW_two_offsets (hξ : 0 < ξ) (hw : ∀ i, 0 < w i) :
    fleetW ξ w [1 / ξ * Real.logb 2 (w 0), 1 / ξ * Real.logb 2 (w 1)] = -(1 / ξ) := by
  rw [fleetW_offset hξ.ne' hw]
  have : ([1 / ξ * Real.logb 2 (w 0), 1 / ξ * Real.logb 2 (w 1)].mapIdx fun i v =>
      (2 : ℝ) ^ (-ξ * (v - 1 / ξ * Real.logb 2 (w i)))).sum = 2 := by
    simp only [List.mapIdx_cons, List.mapIdx_nil, List.sum_cons, List.sum_nil, zero_add, sub_self,
      mul_zero, Real.rpow_zero, add_zero]
    norm_num
  rw [this, Real.logb_self_eq_one one_lt_two, mul_one]

/-- **The rate and the weights are determined by the aggregate** of the fleets with at most `N ≥ 2`
robots, the weights for the robots in these fleets.

* `ξ`, `ξ'`, `w`, `w'`: two rates and two sequences of weights (implicit)
* `hξ`, `hξ'`: the rates are positive
* `hw`, `hw'`: the weights are positive
* `N`, `hN`: the largest size, `2 ≤ N` (`N` implicit)
* `h`: the two aggregates agree on the non-empty lists of length at most `N`

The result: the rates are equal and `w i = w' i` for `i < N`. -/
theorem fleetW_params_unique (hξ : 0 < ξ) (hξ' : 0 < ξ') (hw : ∀ i, 0 < w i) (hw' : ∀ i, 0 < w' i)
    {N : ℕ} (hN : 2 ≤ N)
    (h : ∀ l : List ℝ, l ≠ [] → l.length ≤ N → fleetW ξ w l = fleetW ξ' w' l) :
    ξ = ξ' ∧ ∀ i, i < N → w i = w' i := by
  have e₀ : 1 / ξ * Real.logb 2 (w 0) = 1 / ξ' * Real.logb 2 (w' 0) := by
    have := h [0] (List.cons_ne_nil _ _) (by simp; omega)
    rw [fleetW_singleton hξ.ne' hw, fleetW_singleton hξ'.ne' hw'] at this
    linarith
  have e₁ : 1 / ξ * Real.logb 2 (w 1) = 1 / ξ' * Real.logb 2 (w' 1) := by
    have := tendsto_nhds_unique ((tendsto_fleetW_first hξ hw).congr fun x =>
      h [x, 0] (List.cons_ne_nil _ _) (by simpa using hN)) (tendsto_fleetW_first hξ' hw')
    linarith
  have hξξ : ξ = ξ' := by
    have := h [1 / ξ * Real.logb 2 (w 0), 1 / ξ * Real.logb 2 (w 1)] (List.cons_ne_nil _ _)
      (by simpa using hN)
    rw [fleetW_two_offsets hξ hw, e₀, e₁, fleetW_two_offsets hξ' hw', neg_inj, one_div,
      one_div] at this
    exact inv_injective this
  subst hξξ
  refine ⟨rfl, fun i hi => ?_⟩
  have hs : ∀ a : ℝ, ((List.replicate i (0 : ℝ) ++ [a]).mapIdx (wTerm ξ w)).sum
      = ((List.replicate i (0 : ℝ) ++ [a]).mapIdx (wTerm ξ w')).sum := by
    intro a
    have h' := h (List.replicate i 0 ++ [a]) (by simp) (by simp; omega)
    exact Real.logb_injOn_pos one_lt_two (wSum_pos hw (by simp)) (wSum_pos hw' (by simp))
      (mul_left_cancel₀ (neg_ne_zero.2 (one_div_ne_zero hξ.ne')) h')
  have h₀ := hs 0
  have h₁ := hs 1
  simp only [sum_mapIdx_append_cons, List.length_replicate, wTerm, mul_zero, Real.rpow_zero,
    mul_one] at h₀ h₁
  have hq : (2 : ℝ) ^ (-ξ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hξ)
  have : (w i - w' i) * (1 - (2 : ℝ) ^ (-ξ)) = 0 := by linarith
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (sub_pos.2 hq).ne')

/-! ### The characterisation -/

/-- **The axioms without anonymity imply the weighted form** (Proposition 14 of the note, necessity
in the sense of decision 15): a fleet functional on lists of arbitrary reals with the monotonicity
part of (sP2a), (sP3a), (sP4b), (sP5n) and `AxiomSP8off` is a positive multiple of
`−(1/ξ) log₂ ∑_i w_i 2^(−ξ v_i)` with a rate `ξ > 0` and weights `w_i > 0`.  Status [proved in Lean,
standard axioms only].

* `Φ`: the fleet functional (implicit)
* `h2`: monotonicity
* `h3`: (sP3a), independence
* `h4`: (sP4b), a robot of very large steerability is neutral
* `h5`: (sP5n), ordinal delay invariance for fleets of one size
* `h8`: (sP8) for a single robot, up to a constant

The result is `FleetWeightForm univ Φ`. -/
theorem fleetWeightForm_of_axioms (h2 : SPIncreasing univ Φ) (h3 : AxiomSP3a univ Φ)
    (h4 : AxiomSP4b univ Φ) (h5 : AxiomSP5n univ Φ) (h8 : AxiomSP8off univ Φ) :
    FleetWeightForm univ Φ := by
  set c := Φ [0] with hc
  obtain ⟨hκ, hlin⟩ := additive_strictMono_linear (fun x => Φ [x] - c)
    (fun x y hxy => sub_lt_sub_right (h2 [] [] x y (valuesIn_univ _) (valuesIn_univ _)
      (mem_univ _) (mem_univ _) hxy) _)
    (fun x y => by linarith [h8 x (mem_univ _) y (mem_univ _) (mem_univ _) (mem_univ _)])
  set κ := Φ [1] - c with hκdef
  have hone : ∀ x : ℝ, Φ [x] = κ * x + c := fun x => by linarith [hlin x]
  have hsh : ∀ l : List ℝ, l ≠ [] → ∀ d : ℝ, Φ (l.map (· + d)) = Φ l + κ * d := by
    refine shift_of_compare h5 fun n hn v d ε hε => ?_
    obtain ⟨Z, hZ, h₁, h₂⟩ := sP4b_exists_tail h4 (List.cons_ne_nil ((v - c) / κ) []) d
      (n - 1) ε hε
    rw [hone, mul_div_cancel₀ _ hκ.ne', sub_add_cancel] at h₁
    rw [List.map_singleton, hone, mul_add, mul_div_cancel₀ _ hκ.ne',
      show v - c + κ * d + c = v + κ * d by ring] at h₂
    exact ⟨[(v - c) / κ] ++ Z, by simp [hZ]; omega, h₁, h₂⟩
  have hup := fun (N : ℕ) (hN : 3 ≤ N) => weight_upto_size h2 h3 h4 hκ hsh hN
  choose! ξ w hξ hw hform using hup
  have hu : ∀ N M : ℕ, 3 ≤ N → N ≤ M → ξ N = ξ M ∧ ∀ i, i < N → w N i = w M i := by
    intro N M hN hNM
    refine fleetW_params_unique (hξ N hN) (hξ M (hN.trans hNM)) (hw N hN) (hw M (hN.trans hNM))
      (by omega) fun l hl hlen => ?_
    exact mul_left_cancel₀ hκ.ne' ((hform N hN l hl hlen).symm.trans
      (hform M (hN.trans hNM) l hl (hlen.trans hNM)))
  refine ⟨κ, ξ 3, fun i => w (i + 3) i, hκ, hξ 3 le_rfl, fun i => hw _ (by omega) i,
    fun l hl _ => ?_⟩
  rw [hform (l.length + 3) (by omega) l hl (by omega), ← (hu 3 (l.length + 3) le_rfl (by omega)).1]
  congr 1
  exact fleetW_congr fun i hi => ((hu (i + 3) (l.length + 3) (by omega) (by omega)).2 i
    (by omega)).symm

/-- **The characterisation of the weighted aggregate** (Proposition 14 of the note, repaired): a
fleet functional on lists of arbitrary reals has the weighted form iff it satisfies monotonicity,
(sP3a), (sP4b), (sP5n) and (sP8) for a single robot up to a constant.  Status [proved in Lean,
standard axioms only].

* `Φ`: the fleet functional (implicit)

The result is that equivalence. -/
theorem fleetWeightForm_iff :
    FleetWeightForm univ Φ ↔
      SPIncreasing univ Φ ∧ AxiomSP3a univ Φ ∧ AxiomSP4b univ Φ ∧ AxiomSP5n univ Φ ∧
        AxiomSP8off univ Φ := by
  constructor
  · intro h
    obtain ⟨h2, h3, h4, h5, h8⟩ := axioms_of_fleetWeightForm h
    exact ⟨h2.1, h3, h4, h5.sP5n, h8⟩
  · rintro ⟨h2, h3, h4, h5, h8⟩
    exact fleetWeightForm_of_axioms h2 h3 h4 h5 h8

/-- **With (sP8) as stated**, the weight of the first robot is 1 and the other weights are free.
Status [proved in Lean, standard axioms only].

* `Φ`: the fleet functional (implicit)

The result is: `Φ` is a positive multiple of `fleetW ξ w` with `ξ > 0`, positive weights and
`w 0 = 1` iff it satisfies monotonicity, (sP3a), (sP4b), (sP5n) and (sP8). -/
theorem fleetWeightForm_sP8_iff :
    (∃ (κ ξ : ℝ) (w : ℕ → ℝ), 0 < κ ∧ 0 < ξ ∧ (∀ i, 0 < w i) ∧ w 0 = 1 ∧
      ∀ l : List ℝ, l ≠ [] → Φ l = κ * fleetW ξ w l) ↔
      SPIncreasing univ Φ ∧ AxiomSP3a univ Φ ∧ AxiomSP4b univ Φ ∧ AxiomSP5n univ Φ ∧
        AxiomSP8 univ Φ := by
  constructor
  · rintro ⟨κ, ξ, w, hκ, hξ, hw, hw₀, h⟩
    obtain ⟨h2, h3, h4, h5, -⟩ := axioms_of_fleetWeightForm (D := univ) (Φ := Φ)
      ⟨κ, ξ, w, hκ, hξ, hw, fun l hl _ => h l hl⟩
    exact ⟨h2.1, h3, h4, h5.sP5n, (axiomSP8_weight_iff hκ hξ hw h).2 hw₀⟩
  · rintro ⟨h2, h3, h4, h5, h8⟩
    have h₀ : Φ [0] = 0 := by
      have := h8 0 (mem_univ _) 0 (mem_univ _) (mem_univ _)
      rw [add_zero] at this
      linarith
    obtain ⟨κ, ξ, w, hκ, hξ, hw, h⟩ := fleetWeightForm_of_axioms h2 h3 h4 h5
      fun x hx y hy _ hxy => by rw [h₀, add_zero]; exact h8 x hx y hy hxy
    have h' : ∀ l : List ℝ, l ≠ [] → Φ l = κ * fleetW ξ w l := fun l hl => h l hl (valuesIn_univ _)
    exact ⟨κ, ξ, w, hκ, hξ, hw, (axiomSP8_weight_iff hκ hξ hw h').1 h8, h'⟩

/-- **The parameters of the weighted form are determined by the functional**.

* `κ`, `κ'`: the two factors (implicit)
* `ξ`, `ξ'`: the two rates (implicit)
* `w`, `w'`: the two sequences of weights (implicit)
* `hκ`: `0 < κ`
* `hξ`, `hξ'`: the rates are positive
* `hw`, `hw'`: the weights are positive
* `h`: the two forms agree on the non-empty lists

The result is `κ = κ' ∧ ξ = ξ' ∧ w = w'`. -/
theorem fleetWeightForm_unique {κ κ' : ℝ} (hκ : 0 < κ) (hξ : 0 < ξ) (hξ' : 0 < ξ')
    (hw : ∀ i, 0 < w i) (hw' : ∀ i, 0 < w' i)
    (h : ∀ l : List ℝ, l ≠ [] → κ * fleetW ξ w l = κ' * fleetW ξ' w' l) :
    κ = κ' ∧ ξ = ξ' ∧ w = w' := by
  have a := h [0] (List.cons_ne_nil _ _)
  have b := h [1] (List.cons_ne_nil _ _)
  rw [fleetW_singleton hξ.ne' hw, fleetW_singleton hξ'.ne' hw'] at a b
  have hk : κ = κ' := by linarith
  subst hk
  have key := fun N (hN : 2 ≤ N) => fleetW_params_unique hξ hξ' hw hw' hN
    fun l hl _ => mul_left_cancel₀ hκ.ne' (h l hl)
  exact ⟨rfl, (key 2 le_rfl).1, funext fun i => (key (i + 2) (by omega)).2 i (by omega)⟩

/-- **Anonymity follows from inequality aversion**: the characterisation of F on arbitrary reals
(`fleetSumForm_iff`) holds with (sP6a) in place of (sP1a), because (sP6a) makes all weights equal
and (sP8) makes the first one 1.  Status [proved in Lean, standard axioms only].

* `Φ`: the fleet functional (implicit)

The result is: `Φ` is a positive multiple of F iff it satisfies monotonicity, (sP3a), (sP4b),
(sP5n), (sP6a) and (sP8). -/
theorem fleetSumForm_iff_sP6a :
    FleetSumForm univ Φ ↔
      SPIncreasing univ Φ ∧ AxiomSP3a univ Φ ∧ AxiomSP4b univ Φ ∧ AxiomSP5n univ Φ ∧
        AxiomSP6a univ Φ ∧ AxiomSP8 univ Φ := by
  constructor
  · intro h
    obtain ⟨κ, ξ, hκ, hξ, h⟩ := h
    have h' : ∀ l : List ℝ, l ≠ [] → Φ l = κ * fleetW ξ (fun _ => 1) l := fun l hl => by
      rw [h l hl (valuesIn_univ _), fleetW_one]
    obtain ⟨h2, h3, h4, h5, h8⟩ := fleetWeightForm_sP8_iff.1
      ⟨κ, ξ, fun _ => 1, hκ, hξ, fun _ => one_pos, rfl, h'⟩
    exact ⟨h2, h3, h4, h5, (axiomSP6a_weight_iff hκ hξ (fun _ => one_pos) h').2 fun _ _ => rfl, h8⟩
  · rintro ⟨h2, h3, h4, h5, h6, h8⟩
    obtain ⟨κ, ξ, w, hκ, hξ, hw, hw₀, h⟩ := fleetWeightForm_sP8_iff.2 ⟨h2, h3, h4, h5, h8⟩
    have hw₁ := (axiomSP6a_weight_iff hκ hξ hw h).1 h6
    refine ⟨κ, ξ, hκ, hξ, fun l hl _ => ?_⟩
    rw [h l hl, ← fleetW_one, fleetW_congr fun i _ => (hw₁ i 0).trans hw₀]

end Steerability

end SafeAgents

import Trial.Measurable.WalkForm

/-!
# A continuous example: a person rides on a line (Checkpoint 7), the power quantities

For the model of `WalkForm.lean`, with the speeds `v s > 0`, the rate `Λ > 0` of the bell, goals
"end in the interval `[a, b)`" to the right of the start `p`, and the discount rate `ω ≥ 0`:

* the capability is `Λ/(Λ + ω) (e^(−(Λ + ω)(a − p)/v) − e^(−(Λ + ω)(b − p)/v))` (`rideCap`), with
  the speed `v` of the vehicle: during the ride (`cap_ride`), and before the robot's choice with the
  speed that the robot will choose (`cap_choice`);
* count, individual and present power are the sums and logarithms of these numbers
  (`powers_choice`);
* the powerlessness of long-term power during the ride is
  `κ ω_r/(Λ + ω_r) 2^(−η P) + Λ/(Λ + ω_r) c`, with `c` at the end; before the choice, which takes
  no time, it is that of the chosen vehicle [by hand, from `KernelForm.powerLow_eq`].

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents.WalkExample

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

/-- the goal to end in `[g.1, g.2)`: `g`: the interval; `x`: the state

* `g`: a pair of numbers
* `x`: a state of the example -/
noncomputable def inside (g : ℝ × ℝ) (x : St) : Bool :=
  decide (x.1.1 = 0 ∧ g.1 ≤ x.2 ∧ x.2 < g.2)

/-- the closed form of the capability. `Λ`: the rate of the bell; `ω`: the discount rate; `u`: the
speed; `p`: the position; `g`: the interval

* `Λ`: a bound for the intensity of events
* `ω`, `u`, `p`: a number
* `g`: a pair of numbers -/
noncomputable def rideCap (Λ ω u p : ℝ) (g : ℝ × ℝ) : ℝ := Λ / (Λ + ω) *
  (Real.exp (-((Λ + ω) * ((g.1 - p) / u))) - Real.exp (-((Λ + ω) * ((g.2 - p) / u))))

/-- **what the power quantities of the example read**: one person, the listed intervals with weight
1. `goals`: the intervals; `ζ`, `ξ`, `η`, `κ`: the numbers of the metric; `ω`, `ωr`: the two rates;
`r`: the vehicle that the robot chooses; `c`: the powerlessness at the end. The person gets off at
the bell.

* `goals`: a list of pairs of numbers
* `ζ`, `ξ`, `η`, `κ`, `ω`, `ωr`, `c`: a number
* `r`: one of two cases -/
noncomputable def spec (goals : List (ℝ × ℝ)) (ζ ξ η κ ω ωr : ℝ) (r : Bool) (c : ℝ) :
    PowerSpec sig St (ProbabilityMeasure ℝ≥0) Unit (ℝ × ℝ) where
  goals _ := goals
  target _ := inside
  weight _ _ := 1
  ζ _ := ζ
  people _ := 1
  ξ := ξ
  η := η
  κ := κ
  discH := laplaceWeight ω
  discR := laplaceWeight ωr
  aim _ _ := play fun e => e || r
  play := play fun e => e || r
  capEnd _ _ _ := 0
  lowEnd _ := c

/-- the states at which the ride has ended inside the interval form a measurable set. `g`: the
interval.

* `g`: a pair of numbers -/
theorem measurableSet_inside (g : ℝ × ℝ) : MeasurableSet {x : St | inside g x = true} := by
  have h : {x : St | inside g x = true} = {x | x.1.1 = 0} ∩ (Prod.snd ⁻¹' Ico g.1 g.2) := by
    ext x
    simp [inside]
  rw [h]
  exact measurableSet_end.inter (measurable_snd measurableSet_Ico)

variable {Λ ω ωr : ℝ} {v : Bool → ℝ}

/-- the discount weight of a move is measurable. `Λ`, `v`: the rate and the speeds; `ω`: the
discount rate.

* `Λ`: a bound for the intensity of events
* `v`: a number for each of the two cases
* `ω`: a number -/
theorem measurable_weight (Λ : ℝ) (v : Bool → ℝ) (ω : ℝ) :
    Measurable ((form Λ v).weight (laplaceWeight ω)) := by
  have hv : Measurable v := .of_discrete
  have h1 : Measurable fun m : Move sig St => (m.y.2 - m.src.2) / v m.src.1.2 :=
    (Move.measurable_y.snd.sub Move.measurable_src.snd).div (hv.comp Move.measurable_src.fst.snd)
  have h2 : Measurable fun m : Move sig St =>
      cond (m.e : Bool) ((m.y.2 - m.src.2) / v m.src.1.2) 0 := by
    have h3 : Measurable fun m : Move sig St => cond (m.e : Bool) (1 : ℝ) 0 :=
      (Measurable.of_discrete (f := fun e : sig.E => cond (e : Bool) (1 : ℝ) 0)).comp
        Move.measurable_e
    have h4 : ∀ (b : Bool) (t : ℝ), cond b t 0 = cond b 1 0 * t := by
      intro b t
      cases b <;> simp
    have h5 : (fun m : Move sig St => cond (m.e : Bool) ((m.y.2 - m.src.2) / v m.src.1.2) 0)
        = fun m => cond (m.e : Bool) 1 0 * ((m.y.2 - m.src.2) / v m.src.1.2) :=
      funext fun m => h4 m.e _
    rw [h5]
    exact h3.mul h1
  exact (measurable_laplaceWeight ω).comp (measurable_fixedWait.comp h2.real_toNNReal)

/-- the discount of the ride of duration `τ`

* `Λ`: a bound for the intensity of events (implicit)
* `v`: a number for each of the two cases (implicit)
* `ω`, `p`: a number
* `act`: a map of the two cases
* `s`: one of two cases
* `τ`: a number, not negative
* `hv`: `∀ (s : Bool), 0 < v s` -/
theorem weight_ride (hv : ∀ s, 0 < v s) (ω : ℝ) (act : Bool → Bool) (s : Bool) (p : ℝ) (τ : ℝ≥0) :
    (form Λ v).weight (laplaceWeight ω) (mv v act ((1, s), p) τ) = Real.exp (-(ω * τ)) := by
  have h1 : (p + v s * τ - p) / v s = τ := by
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (hv s).ne']
  show laplaceWeight ω (ProbabilityMeasure.fixedWait ((p + v s * τ - p) / v s).toNNReal) = _
  rw [h1, Real.toNNReal_coe, laplaceWeight_fixedWait]

/-- **the capability during the ride**. `hΛ`, `hω`, `hv`: the signs of the rates and speeds; `hg`:
the interval begins at or after the position `p`.

* `Λ`: a bound for the intensity of events (implicit)
* `ω`, `p`: a number (implicit)
* `v`: a number for each of the two cases (implicit)
* `goals`: a list of pairs of numbers
* `ζ`, `ξ`, `η`, `κ`, `ωr`, `c`: a number
* `r`, `s`: one of two cases
* `g`: a pair of numbers (implicit)
* `hΛ`, `hω`, `hv`, `hg`: `0 < Λ`; `0 ≤ ω`; `∀ (s : Bool), 0 < v s`; `p ≤ g.1`
* `hg'`: `g.1 ≤ g.2` -/
theorem cap_ride (hΛ : 0 < Λ) (hω : 0 ≤ ω) (hv : ∀ s, 0 < v s) (goals : List (ℝ × ℝ))
    (ζ ξ η κ ωr : ℝ) (r : Bool) (c : ℝ) (s : Bool) {p : ℝ} {g : ℝ × ℝ} (hg : p ≤ g.1)
    (hg' : g.1 ≤ g.2) : (form Λ v).powerCap (spec goals ζ ξ η κ ω ωr r c) () g ((1, s), p)
      = rideCap Λ ω (v s) p g := by
  have := isProbabilityMeasure_expWait hΛ
  have hh : MeasurableSet {m : Move sig St | (form Λ v).hit (inside g) m = true} := by
    have : {m : Move sig St | (form Λ v).hit (inside g) m = true}
        = Move.e ⁻¹' {e | (e : Bool) = true} ∩ Move.dst ⁻¹' {x | inside g x = true} := by
      ext m
      exact Bool.and_eq_true_iff
    rw [this]
    exact (Move.measurable_e .of_discrete).inter (Move.measurable_dst (measurableSet_inside g))
  show (if inside g ((1, s), p) then (1 : ℝ) else _) = _
  rw [ite_eq_right (by simp [inside])]
  refine (value_step hΛ (fun e => e || r) (measurable_weight Λ v ω)
    (Measurable.ite hh measurable_const measurable_const)
    (Measurable.ite hh measurable_const measurable_const) measurable_const
    (show ((1, s), p).1.1 ≠ (0 : Fin 3) by simp)).trans ?_
  set lo : ℝ≥0 := ((g.1 - p) / v s).toNNReal with hlo
  set hi : ℝ≥0 := ((g.2 - p) / v s).toNNReal with hhi
  have hl : (lo : ℝ) = (g.1 - p) / v s := Real.coe_toNNReal _ (div_nonneg (by linarith) (hv s).le)
  have hr : (hi : ℝ) = (g.2 - p) / v s := Real.coe_toNNReal _ (div_nonneg (by linarith) (hv s).le)
  have hle : lo ≤ hi := by
    rw [← NNReal.coe_le_coe, hl, hr]
    exact div_le_div_of_nonneg_right (by linarith) (hv s).le
  have hint : Integrable (fun t : ℝ≥0 => Real.exp (-(ω * (t : ℝ)))) (expWait Λ) :=
    integrable_of_le_one _ (measurable_expNeg ω) (norm_expNeg_le_one hω)
  have key : ∀ τ : ℝ≥0, (form Λ v).hit (inside g) (mv v (fun e => e || r) ((1, s), p) τ) = true ↔
      τ ∈ Ici lo \ Ici hi := fun τ => by
    have e1 : (form Λ v).hit (inside g) (mv v (fun e => e || r) ((1, s), p) τ)
        = decide ((0 : Fin 3) = 0 ∧ g.1 ≤ p + v s * τ ∧ p + v s * τ < g.2) := rfl
    rw [e1, decide_eq_true_iff, mem_sdiff, mem_Ici, mem_Ici, not_le, ← NNReal.coe_le_coe,
      ← NNReal.coe_lt_coe, hl, hr, div_le_iff₀ (hv s), lt_div_iff₀ (hv s)]
    constructor
    · rintro ⟨-, h1, h2⟩
      constructor <;> linarith
    · rintro ⟨h1, h2⟩
      refine ⟨rfl, ?_, ?_⟩ <;> linarith
  have h3 : ∀ τ : ℝ≥0, (form Λ v).weight (laplaceWeight ω) (mv v (fun e => e || r) ((1, s), p) τ)
      * ((if (form Λ v).hit (inside g) (mv v (fun e => e || r) ((1, s), p) τ) then (1 : ℝ) else 0)
        + (if (form Λ v).hit (inside g) (mv v (fun e => e || r) ((1, s), p) τ) then (0 : ℝ) else 1)
        * (form Λ v).linValue ((form Λ v).weight (laplaceWeight ω)) (play fun e => e || r)
          (fun m => if (form Λ v).hit (inside g) m then 1 else 0)
          (fun m => if (form Λ v).hit (inside g) m then 0 else 1) (fun _ => 0)
          (mv v (fun e => e || r) ((1, s), p) τ).dst)
      = (Ici lo \ Ici hi).indicator (fun t : ℝ≥0 => Real.exp (-(ω * (t : ℝ)))) τ := fun τ => by
    rw [value_end hΛ _ _ _ _ _ (show (mv v (fun e => e || r) ((1, s), p) τ).dst.1.1 = 0 from rfl),
      weight_ride hv]
    by_cases ht : τ ∈ Ici lo \ Ici hi
    · rw [indicator_of_mem ht, ite_eq_left ((key τ).2 ht)]
      ring
    · rw [indicator_of_notMem ht, ite_eq_right (fun h => ht ((key τ).1 h))]
      ring
  refine (integral_congr_ae (ae_of_all _ h3)).trans ?_
  rw [integral_indicator (measurableSet_Ici.diff measurableSet_Ici),
    setIntegral_sdiff measurableSet_Ici hint.integrableOn (Ici_subset_Ici.2 hle),
    setIntegral_Ici_expWait hΛ hω, setIntegral_Ici_expWait hΛ hω, hl, hr, rideCap,
    ← Real.exp_add, ← Real.exp_add]
  ring_nf

/-- **the capability before the robot's choice** is that of the ride with the chosen vehicle `r`.
The other arguments: as in `cap_ride`.

* `Λ`: a bound for the intensity of events (implicit)
* `ω`, `p`: a number (implicit)
* `v`: a number for each of the two cases (implicit)
* `goals`: a list of pairs of numbers
* `ζ`, `ξ`, `η`, `κ`, `ωr`, `c`: a number
* `r`, `s`: one of two cases
* `g`: a pair of numbers (implicit)
* `hΛ`, `hω`, `hv`, `hg`: `0 < Λ`; `0 ≤ ω`; `∀ (s : Bool), 0 < v s`; `p ≤ g.1`
* `hg'`: `g.1 ≤ g.2` -/
theorem cap_choice (hΛ : 0 < Λ) (hω : 0 ≤ ω) (hv : ∀ s, 0 < v s) (goals : List (ℝ × ℝ))
    (ζ ξ η κ ωr : ℝ) (r : Bool) (c : ℝ) (s : Bool) {p : ℝ} {g : ℝ × ℝ} (hg : p ≤ g.1)
    (hg' : g.1 ≤ g.2) : (form Λ v).powerCap (spec goals ζ ξ η κ ω ωr r c) () g ((2, s), p)
      = rideCap Λ ω (v r) p g := by
  have := isProbabilityMeasure_expWait hΛ
  have hh : MeasurableSet {m : Move sig St | (form Λ v).hit (inside g) m = true} := by
    have : {m : Move sig St | (form Λ v).hit (inside g) m = true}
        = Move.e ⁻¹' {e | (e : Bool) = true} ∩ Move.dst ⁻¹' {x | inside g x = true} := by
      ext m
      exact Bool.and_eq_true_iff
    rw [this]
    exact (Move.measurable_e .of_discrete).inter (Move.measurable_dst (measurableSet_inside g))
  rw [← cap_ride hΛ hω hv goals ζ ξ η κ ωr r c r hg hg']
  show (if inside g ((2, s), p) then (1 : ℝ) else _) = (if inside g ((1, r), p) then (1 : ℝ) else _)
  have h0 : ∀ (k : Fin 3) (b : Bool), k ≠ 0 → ¬ inside g ((k, b), p) = true := fun k b hk => by
    simp [inside, hk]
  rw [ite_eq_right (h0 2 s (by decide)), ite_eq_right (h0 1 r (by decide))]
  refine (value_step hΛ (fun e => e || r) (measurable_weight Λ v ω)
    (Measurable.ite hh measurable_const measurable_const)
    (Measurable.ite hh measurable_const measurable_const) measurable_const
    (show ((2, s), p).1.1 ≠ (0 : Fin 3) by simp)).trans ?_
  have hw : ∀ τ : ℝ≥0, (form Λ v).weight (laplaceWeight ω)
      (mv v (fun e => e || r) ((2, s), p) τ) = 1 := fun τ => by
    show laplaceWeight ω (ProbabilityMeasure.fixedWait (0 : ℝ).toNNReal) = 1
    rw [Real.toNNReal_zero, laplaceWeight_fixedWait]
    simp
  have hn : ∀ τ : ℝ≥0, (form Λ v).hit (inside g) (mv v (fun e => e || r) ((2, s), p) τ) = false :=
    fun _ => rfl
  simp only [hw, hn, Bool.false_eq_true, ite_false, one_mul, zero_add]
  refine (integral_const (μ := expWait Λ) ((form Λ v).linValue _ _ _ _ _ ((1, r), p))).trans ?_
  rw [probReal_univ, one_smul]
  rfl

/-- **count, individual and present power before the robot's choice**, as closed expressions, for
intervals that begin at or after the position `p`. `hξ`: the exponent is not 0; the other arguments:
as in `cap_ride`. Present power is individual power, since there is one person of weight 1.

* `Λ`: a bound for the intensity of events (implicit)
* `ω`, `p`, `ξ`: a number (implicit)
* `v`: a number for each of the two cases (implicit)
* `goals`: a list of pairs of numbers (implicit)
* `ζ`, `η`, `κ`, `ωr`, `c`: a number
* `r`, `s`: one of two cases
* `hΛ`, `hω`, `hv`, `hg`: `0 < Λ`; `0 ≤ ω`; `∀ (s : Bool), 0 < v s`; `∀ g ∈ goals, p ≤ g.1 ∧ g.1 ≤
  g.2`
* `hξ`: `ξ ≠ 0` -/
theorem powers_choice (hΛ : 0 < Λ) (hω : 0 ≤ ω) (hv : ∀ s, 0 < v s) {goals : List (ℝ × ℝ)}
    {p : ℝ} (hg : ∀ g ∈ goals, p ≤ g.1 ∧ g.1 ≤ g.2) (ζ η κ ωr : ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) (r : Bool)
    (c : ℝ) (s : Bool) : let P := spec goals ζ ξ η κ ω ωr r c
      P.countOf ((form Λ v).powerCap P) () ((2, s), p)
          = (goals.map fun g => rideCap Λ ω (v r) p g ^ ζ).sum ∧
        P.indivOf ((form Λ v).powerCap P) () ((2, s), p)
          = 1 / ζ * Real.logb 2 (goals.map fun g => rideCap Λ ω (v r) p g ^ ζ).sum ∧
        P.presentOf ((form Λ v).powerCap P) ((2, s), p)
          = 1 / ζ * Real.logb 2 (goals.map fun g => rideCap Λ ω (v r) p g ^ ζ).sum := by
  intro P
  have h1 : P.countOf ((form Λ v).powerCap P) () ((2, s), p)
      = (goals.map fun g => rideCap Λ ω (v r) p g ^ ζ).sum := by
    refine congrArg List.sum (List.map_congr_left fun g hm => ?_)
    show 1 * (form Λ v).powerCap P () g ((2, s), p) ^ ζ = _
    rw [one_mul, cap_choice hΛ hω hv goals ζ ξ η κ ωr r c s (hg g hm).1 (hg g hm).2]
  have h2 : P.indivOf ((form Λ v).powerCap P) () ((2, s), p)
      = 1 / ζ * Real.logb 2 (goals.map fun g => rideCap Λ ω (v r) p g ^ ζ).sum := by
    rw [← h1]
    rfl
  refine ⟨h1, h2, ?_⟩
  rw [← h2]
  show -(1 / ξ) * Real.logb 2 (∑ _h : Unit, (1 : ℝ) * (2 : ℝ) ^ (-(ξ * _))) = _
  simp only [Finset.univ_unique, Finset.sum_singleton, one_mul]
  rw [Real.logb_rpow two_pos (by norm_num)]
  field_simp

end SafeAgents.WalkExample

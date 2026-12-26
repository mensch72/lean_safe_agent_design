import Trial.Steer.StrategicFleetSuff
import Trial.Steer.StrategicJoint
import Trial.Steer.StrategicNull

/-!
# Trial: discounting the attainment steerability (plan task 4.5, part (A))

Remark 1 of the steerability note.  If all goals are resolved at a common time `T`, discounting
multiplies every attainment capability by the same factor `γ^T` (`discounted`).  The remark is about
the attainment quantities with `ζ′₊ = ζ`.

* **The shift.** S⁺_r (`attSteer_discounted`), S⁺_R (`jointAttSteer_discounted`), F⁺
  (`fleetAttSteer_discounted`) and I_h all shift by `ζ T log₂ γ`.  Human power
  `I_h = log₂ ∑_g p_h(g)^ζ` is the functional `steerAtt ζ` of the capabilities of the world goals,
  so `steerAtt_discounted` is its case.
* **What is unaffected.**  Every inequality `A + a ≤ B` between two values of `steerAtt ζ` that
  differ by a constant (`steerAtt_discounted_add_le`): the two bounds of the note's Theorem 1, the
  first claim of its Corollary 2 and `S⁺_R ≥ S⁺_r`, the last one as a theorem
  (`prop8c_discounted`).  Every comparison of two values of F⁺ for fleets of one size
  (`fleet_shift_lt_iff`), and so Proposition 6(a), which `prop6a` states for every level `x`.
  Equation (16), since `eq16_real` holds for every list of reals (`eq16_discounted`).
* **What is not.**  `S⁺_r ≥ 0` fails for every deterministic open-loop robot
  (`attSteer_discounted_neg`), and `S⁺_R ≤ ∑_r S⁺_r` fails for every product fleet of two or more
  robots (`prop8b_discounted_fails`): there the discounted values satisfy
  `S⁺_R = ∑_r S⁺_r − (n − 1) ζ T log₂ γ` (`prop8a_discounted`).
* **More than the remark says.**  By the same equation `S⁺_R ≥ ∑_r S⁺_r` holds on product fleets for
  the discounted values (`sum_discounted_le_joint`), and with it the second claim of Corollary 2.
-/

namespace SafeAgents

namespace Steerability

open StratSetting

variable {Str Ω : Type}

/-- **the discounted capabilities**, if all goals are resolved at the common time `T`: every
capability times `γ^T`.

* `γ`: the discount factor of one step
* `T`: the number of steps until the goals are resolved
* `caps`: the undiscounted capabilities

The result is the list of the numbers `γ^T x`. -/
def discounted (γ : ℝ) (T : ℕ) (caps : List ℝ) : List ℝ := caps.map (γ ^ T * ·)

/-- **Remark 1, the shift**: discounting adds `ζ T log₂ γ` to `log₂ ∑ x^ζ`.  For the capabilities of
the world goals this is the claim on human power `I_h`.

* `ζ`: the exponent
* `hζ`: the hypothesis `ζ ≠ 0`
* `γ`: the discount factor of one step
* `hγ`: the hypothesis `0 < γ`
* `T`: the number of steps
* `caps`: the undiscounted capabilities
* `hc`: the hypothesis that they are `≥ 0`
* `hs`: the hypothesis `0 < ∑ x^ζ`, that is, some capability is positive

The result is `steerAtt ζ (discounted γ T caps) = steerAtt ζ caps + ζ T log₂ γ`. -/
theorem steerAtt_discounted (ζ : ℝ) (hζ : ζ ≠ 0) (γ : ℝ) (hγ : 0 < γ) (T : ℕ) (caps : List ℝ)
    (hc : ∀ x ∈ caps, 0 ≤ x) (hs : 0 < (caps.map fun x => x ^ ζ).sum) :
    steerAtt ζ (discounted γ T caps) = steerAtt ζ caps + ζ * T * Real.logb 2 γ := by
  have hpos : ∃ x ∈ caps, 0 < x := by
    by_contra hne
    push Not at hne
    refine hs.ne' (List.sum_eq_zero fun y hy => ?_)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    show x ^ ζ = 0
    rw [le_antisymm (hne x hx) (hc x hx), Real.zero_rpow hζ]
  rw [discounted, steerAtt_discount ζ _ (pow_pos hγ T) caps hc hpos, Real.logb_pow]
  ring

/-- the capabilities of a list of events are `≥ 0`.

* `x`: a number
* `Str`, `Ω`: the strategies and the outcomes of `s`
* `s`: the setting
* `hs`: the hypothesis that `s` satisfies its laws at the outcomes that occur
* `cells`: the list of events

The result is that every member of `[p(c) | c ∈ cells]` is `≥ 0`. -/
theorem attCaps_nonneg (s : StratSetting ℝ Str Ω) (hs : s.WFSupp) (cells : List (Ω → Bool)) :
    ∀ x ∈ cells.map s.attCap, 0 ≤ x := fun x hx => by
  obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
  exact (cap_mem_unit s hs _).1

/-- **Remark 1 for `S⁺_r`**: discounting shifts it by `ζ T log₂ γ`.

* `Str`, `Ω`: the strategies and the outcomes of `s`
* `ζ`: the exponent `ζ′₊ = ζ`
* `hζ`: the hypothesis `ζ ≠ 0`
* `γ`: the discount factor of one step
* `hγ`: the hypothesis `0 < γ`
* `T`: the number of steps
* `s`: the setting
* `hs`: the hypothesis that `s` satisfies its laws at the outcomes that occur
* `cells`: the cells of a robot
* `hc`: the hypothesis that it is one of the robots of `s`

The result is that equation for the capabilities of the robot. -/
theorem attSteer_discounted (ζ : ℝ) (hζ : ζ ≠ 0) (γ : ℝ) (hγ : 0 < γ) (T : ℕ)
    (s : StratSetting ℝ Str Ω) (hs : s.WFSupp) (cells : List (Ω → Bool)) (hc : cells ∈ s.robots) :
    steerAtt ζ (discounted γ T (cells.map s.attCap))
      = steerAtt ζ (cells.map s.attCap) + ζ * T * Real.logb 2 γ := by
  refine steerAtt_discounted ζ hζ γ hγ T _ (attCaps_nonneg s hs cells) ?_
  rw [List.map_map]
  exact (attSum_pos_of_wfSupp ζ hζ s hs).1 cells hc

/-- **Remark 1 for `S⁺_R`**: discounting shifts it by `ζ T log₂ γ`.

* `Str`, `Ω`: the strategies and the outcomes of `s`
* `ζ`, `hζ`, `γ`, `hγ`, `T`, `s`, `hs`: as in `attSteer_discounted`

The result is that equation for the capabilities of the joint cells. -/
theorem jointAttSteer_discounted (ζ : ℝ) (hζ : ζ ≠ 0) (γ : ℝ) (hγ : 0 < γ) (T : ℕ)
    (s : StratSetting ℝ Str Ω) (hs : s.WFSupp) :
    steerAtt ζ (discounted γ T ((jointCells s).map s.attCap))
      = jointAttSteer ζ s + ζ * T * Real.logb 2 γ := by
  refine steerAtt_discounted ζ hζ γ hγ T _ (attCaps_nonneg s hs _) ?_
  rw [List.map_map]
  exact (attSum_pos_of_wfSupp ζ hζ s hs).2

/-- the fleet aggregate F of values that are all shifted by `d` is shifted by `d`.

* `ξ'`: the parameter of the aggregate
* `hξ`: the hypothesis `ξ′ ≠ 0`
* `d`: the shift
* `vals`: the robots' values
* `hne`: the hypothesis that there is a robot

The result is `fleet ξ′ (vals + d) = fleet ξ′ vals + d`. -/
theorem fleet_shift (ξ' : ℝ) (hξ : ξ' ≠ 0) (d : ℝ) (vals : List ℝ) (hne : vals ≠ []) :
    fleet ξ' (vals.map (· + d)) = fleet ξ' vals + d := by
  have h : ∀ l : List ℝ, fleet ξ' l
      = -(1 / ξ') * Real.logb 2 (l.map fun x => (2 : ℝ) ^ (-(ξ' * x))).sum := fun l => by
    simp only [fleet, neg_mul]
  rw [h, h, sum_exp_shift, Real.logb_mul (Real.rpow_pos_of_pos two_pos _).ne'
    (sum_exp_pos ξ' hne).ne', Real.logb_rpow two_pos (by norm_num)]
  field_simp
  ring

/-- **Remark 1 for `F⁺`**: discounting shifts it by `ζ T log₂ γ`.

* `Str`, `Ω`: the strategies and the outcomes of `s`
* `ξ'`: the parameter of the fleet aggregate
* `hξ`: the hypothesis `ξ′ ≠ 0`
* `ζ`, `hζ`, `γ`, `hγ`, `T`, `s`, `hs`: as in `attSteer_discounted`
* `hne`: the hypothesis that the fleet has a robot

The result is that equation for `fleet ξ′` of the discounted values of the robots. -/
theorem fleetAttSteer_discounted (ξ' : ℝ) (hξ : ξ' ≠ 0) (ζ : ℝ) (hζ : ζ ≠ 0) (γ : ℝ) (hγ : 0 < γ)
    (T : ℕ) (s : StratSetting ℝ Str Ω) (hs : s.WFSupp) (hne : s.robots ≠ []) :
    fleet ξ' (s.robots.map fun cells => steerAtt ζ (discounted γ T (cells.map s.attCap)))
      = fleetAttSteer ξ' ζ s + ζ * T * Real.logb 2 γ := by
  rw [fleetAttSteer, ← fleet_shift ξ' hξ _ _ (by simpa using hne), List.map_map]
  exact congrArg (fleet ξ') (List.map_congr_left fun cells hc =>
    attSteer_discounted ζ hζ γ hγ T s hs cells hc)

/-! ### What is unaffected -/

/-- **Remark 1, what is unaffected**: an inequality `A + a ≤ B` between two values of `steerAtt ζ`
holds for the discounted capabilities iff it holds for the undiscounted ones.  The bounds of the
note's Theorem 1, `S⁺_R − log₂ m ≤ I_h ≤ S⁺_R + (ζ − 1) log₂ m`, and the first claim of its
Corollary 2, `I_h ≥ S⁺_R − log₂ m`, have this form.

* `ζ`: the exponent
* `hζ`: the hypothesis `ζ ≠ 0`
* `γ`: the discount factor of one step
* `hγ`: the hypothesis `0 < γ`
* `T`: the number of steps
* `a`: the constant
* `p`, `p'`: the two lists of capabilities, for `S⁺_R` those of the joint cells, for `I_h` those of
  the world goals
* `hp`, `hp'`: the hypotheses that they are `≥ 0`
* `hs`, `hs'`: the hypotheses `0 < ∑ x^ζ` for both lists

The result is that equivalence. -/
theorem steerAtt_discounted_add_le (ζ : ℝ) (hζ : ζ ≠ 0) (γ : ℝ) (hγ : 0 < γ) (T : ℕ) (a : ℝ)
    (p p' : List ℝ) (hp : ∀ x ∈ p, 0 ≤ x) (hp' : ∀ x ∈ p', 0 ≤ x)
    (hs : 0 < (p.map fun x => x ^ ζ).sum) (hs' : 0 < (p'.map fun x => x ^ ζ).sum) :
    steerAtt ζ (discounted γ T p) + a ≤ steerAtt ζ (discounted γ T p')
      ↔ steerAtt ζ p + a ≤ steerAtt ζ p' := by
  rw [steerAtt_discounted ζ hζ γ hγ T p hp hs, steerAtt_discounted ζ hζ γ hγ T p' hp' hs']
  constructor <;> intro h <;> linarith

/-- **`S⁺_R ≥ S⁺_r` for the discounted values**, for `0 < ζ ≤ 1` (Proposition 8(c)).

* `Str`, `Ω`: the strategies and the outcomes of `s`
* `ζ`: the exponent `ζ′₊ = ζ`
* `h0`, `h1`: the hypotheses `0 < ζ` and `ζ ≤ 1`
* `γ`: the discount factor of one step
* `hγ`: the hypothesis `0 < γ`
* `T`: the number of steps
* `s`: the setting
* `hs`: the hypothesis that `s` satisfies its laws at the outcomes that occur
* `i`: the index of the robot
* `hi`: the hypothesis that `s` has a robot `i`

The result is that inequality. -/
theorem prop8c_discounted (ζ : ℝ) (h0 : 0 < ζ) (h1 : ζ ≤ 1) (γ : ℝ) (hγ : 0 < γ) (T : ℕ)
    (s : StratSetting ℝ Str Ω) (hs : s.WFSupp) (i : ℕ) (hi : i < s.robots.length) :
    steerAtt ζ (discounted γ T ((s.robots.getD i []).map s.attCap))
      ≤ steerAtt ζ (discounted γ T ((jointCells s).map s.attCap)) := by
  rw [attSteer_discounted ζ h0.ne' γ hγ T s hs _ (getD_mem_of_lt_length s.robots [] i hi),
    jointAttSteer_discounted ζ h0.ne' γ hγ T s hs]
  exact add_le_add_left (prop8c ζ h0 h1 s hs i hi).2 _

/-- **a comparison of two values of F⁺ is unaffected by a common shift**, and so by discounting.
Proposition 6(a) compares F⁺ before and after a change of the robots' values.

* `ξ'`: the parameter of the aggregate
* `hξ`: the hypothesis `ξ′ ≠ 0`
* `d`: the shift, for discounting `ζ T log₂ γ`
* `v`, `v'`: the robots' values before and after
* `hv`, `hv'`: the hypotheses that both fleets have a robot

The result is `fleet ξ′ (v + d) < fleet ξ′ (v′ + d) ↔ fleet ξ′ v < fleet ξ′ v′`. -/
theorem fleet_shift_lt_iff (ξ' : ℝ) (hξ : ξ' ≠ 0) (d : ℝ) (v v' : List ℝ) (hv : v ≠ [])
    (hv' : v' ≠ []) :
    fleet ξ' (v.map (· + d)) < fleet ξ' (v'.map (· + d)) ↔ fleet ξ' v < fleet ξ' v' := by
  rw [fleet_shift ξ' hξ d v hv, fleet_shift ξ' hξ d v' hv', add_lt_add_iff_right]

/-- **(16) for the discounted values**: `min_r S⁺_r − (log₂ n)/ξ′ ≤ F⁺ ≤ min_r S⁺_r`.

* `Str`, `Ω`: the strategies and the outcomes of `s`
* `ξ'`: the parameter of the fleet aggregate
* `hξ`: the hypothesis `0 < ξ′`
* `ζ`: the exponent `ζ′₊ = ζ`
* `γ`: the discount factor of one step
* `T`: the number of steps
* `s`: the setting
* `hne`: the hypothesis that the fleet has a robot

The result is these two bounds, the minimum over the discounted values of the robots.  It is a case
of `eq16_real`, which holds for every list of reals. -/
theorem eq16_discounted (ξ' : ℝ) (hξ : 0 < ξ') (ζ γ : ℝ) (T : ℕ) (s : StratSetting ℝ Str Ω)
    (hne : s.robots ≠ []) :
    let v := s.robots.map fun cells => steerAtt ζ (discounted γ T (cells.map s.attCap))
    minD 0 v - Real.logb 2 s.robots.length / ξ' ≤ fleet ξ' v ∧ fleet ξ' v ≤ minD 0 v := by
  intro v
  have h := eq16_real ξ' hξ v (by simpa [v] using hne)
  rwa [List.length_map] at h

/-! ### What is not -/

/-- **`S⁺_r ≥ 0` fails for the discounted values**: a deterministic open-loop robot has
`S⁺_r = ζ T log₂ γ < 0`.

* `Str`, `Ω`: the strategies and the outcomes of `s`
* `ζ`: the exponent `ζ′₊ = ζ`
* `hζ`: the hypothesis `0 < ζ`
* `γ`: the discount factor of one step
* `h0`, `h1`: the hypotheses `0 < γ` and `γ < 1`
* `T`: the number of steps
* `hT`: the hypothesis `T ≠ 0`
* `s`: the setting
* `hs`: the hypothesis that `s` satisfies its laws at the outcomes that occur
* `i`: the index of the robot
* `hi`: the hypothesis that `s` has a robot `i`
* `ho`: the hypothesis that it is open-loop
* `c`: a cell
* `hc`: the hypothesis that it is a cell of robot `i`
* `hd`: the hypothesis that the robot shows it for sure

The result is that the discounted value is `< 0`; the undiscounted one is 0
(`attSteer_openLoop_det`). -/
theorem attSteer_discounted_neg (ζ : ℝ) (hζ : 0 < ζ) (γ : ℝ) (h0 : 0 < γ) (h1 : γ < 1) (T : ℕ)
    (hT : T ≠ 0) (s : StratSetting ℝ Str Ω) (hs : s.WFSupp) (i : ℕ) (hi : i < s.robots.length)
    (ho : OpenLoop s i) (c : Ω → Bool) (hc : c ∈ s.robots.getD i []) (hd : s.attCap c = 1) :
    steerAtt ζ (discounted γ T ((s.robots.getD i []).map s.attCap)) < 0 := by
  have h := attSteer_openLoop_det ζ hζ s hs i hi ho c hc hd
  rw [attSteer] at h
  rw [attSteer_discounted ζ hζ.ne' γ h0 T s hs _ (getD_mem_of_lt_length s.robots [] i hi), h,
    zero_add]
  exact mul_neg_of_pos_of_neg (mul_pos hζ (Nat.cast_pos.2 (Nat.pos_of_ne_zero hT)))
    (Real.logb_neg one_lt_two h0 h1)

/-- **Proposition 8(a) for the discounted values**: on product fleets
`S⁺_R = ∑_r S⁺_r − (n − 1) ζ T log₂ γ`.

* `Str`, `Ω`: the strategies and the outcomes of the components
* `ζ`: the exponent `ζ′₊ = ζ`
* `hζ`: the hypothesis `0 < ζ`
* `γ`: the discount factor of one step
* `hγ`: the hypothesis `0 < γ`
* `T`: the number of steps
* `ss`: the component settings, one for each of the `n` robots
* `hss`: the hypothesis that every component satisfies its laws and has one robot

The result is that equation. -/
theorem prop8a_discounted (ζ : ℝ) (hζ : 0 < ζ) (γ : ℝ) (hγ : 0 < γ) (T : ℕ)
    (ss : List (StratSetting ℝ Str Ω)) (hss : ∀ s ∈ ss, s.WF ∧ s.robots.length = 1) :
    steerAtt ζ (discounted γ T ((jointCells (StratSetting.prod ss)).map
        (StratSetting.prod ss).attCap))
      = (ss.map fun s => steerAtt ζ (discounted γ T ((s.robots.getD 0 []).map s.attCap))).sum
        - ((ss.length : ℝ) - 1) * (ζ * T * Real.logb 2 γ) := by
  rw [jointAttSteer_discounted ζ hζ.ne' γ hγ T _
    (wfSupp_prod ss fun s hs => ⟨(hss s hs).1.supp, (hss s hs).2⟩), prop8a_prod ζ hζ ss hss,
    List.map_congr_left fun s hs => attSteer_discounted ζ hζ.ne' γ hγ T s (hss s hs).1.supp _
      (getD_mem_of_lt_length s.robots [] 0 (by rw [(hss s hs).2]; exact one_pos))]
  generalize ζ * T * Real.logb 2 γ = d
  have h : ∀ l : List (StratSetting ℝ Str Ω),
      (l.map fun s => steerAtt ζ ((s.robots.getD 0 []).map s.attCap) + d).sum
        = (l.map fun s => attSteer ζ s 0).sum + l.length * d := by
    intro l
    induction l with
    | nil => simp
    | cons s l ih =>
      rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, List.length_cons,
        attSteer]
      push_cast
      ring
  rw [h]
  ring

/-- **on product fleets `S⁺_R ≥ ∑_r S⁺_r` for the discounted values**, for `γ ≤ 1`.  With the first
claim of the note's Corollary 2 this gives its second claim, `I_h ≥ ∑_r S⁺_r − log₂ m`, for the
discounted quantities, too.

* `Str`, `Ω`, `ζ`, `hζ`, `γ`, `hγ`, `T`, `ss`, `hss`: as in `prop8a_discounted`
* `h1`: the hypothesis `γ ≤ 1`
* `hne`: the hypothesis that the fleet has a robot

The result is that inequality. -/
theorem sum_discounted_le_joint (ζ : ℝ) (hζ : 0 < ζ) (γ : ℝ) (hγ : 0 < γ) (h1 : γ ≤ 1) (T : ℕ)
    (ss : List (StratSetting ℝ Str Ω)) (hss : ∀ s ∈ ss, s.WF ∧ s.robots.length = 1)
    (hne : ss ≠ []) :
    (ss.map fun s => steerAtt ζ (discounted γ T ((s.robots.getD 0 []).map s.attCap))).sum
      ≤ steerAtt ζ (discounted γ T ((jointCells (StratSetting.prod ss)).map
          (StratSetting.prod ss).attCap)) := by
  rw [prop8a_discounted ζ hζ γ hγ T ss hss, le_sub_self_iff]
  refine mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 ?_) (mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg hζ.le (Nat.cast_nonneg T)) (Real.logb_nonpos one_lt_two hγ.le h1))
  exact_mod_cast Nat.one_le_iff_ne_zero.2 (by simpa using hne)

/-- **`S⁺_R ≤ ∑_r S⁺_r` fails for the discounted values**, on every product fleet of two or more
robots, although the robots are independent there (Proposition 8(b)).

* `Str`, `Ω`, `ζ`, `hζ`, `γ`, `T`, `ss`, `hss`: as in `prop8a_discounted`
* `h0`, `h1`: the hypotheses `0 < γ` and `γ < 1`
* `hT`: the hypothesis `T ≠ 0`
* `hn`: the hypothesis that the fleet has at least two robots

The result is `∑_r S⁺_r < S⁺_R` for the discounted values. -/
theorem prop8b_discounted_fails (ζ : ℝ) (hζ : 0 < ζ) (γ : ℝ) (h0 : 0 < γ) (h1 : γ < 1) (T : ℕ)
    (hT : T ≠ 0) (ss : List (StratSetting ℝ Str Ω)) (hss : ∀ s ∈ ss, s.WF ∧ s.robots.length = 1)
    (hn : 2 ≤ ss.length) :
    (ss.map fun s => steerAtt ζ (discounted γ T ((s.robots.getD 0 []).map s.attCap))).sum
      < steerAtt ζ (discounted γ T ((jointCells (StratSetting.prod ss)).map
          (StratSetting.prod ss).attCap)) := by
  rw [prop8a_discounted ζ hζ γ h0 T ss hss, lt_sub_iff_add_lt, add_lt_iff_neg_left]
  refine mul_neg_of_pos_of_neg (sub_pos.2 ?_) (mul_neg_of_pos_of_neg
    (mul_pos hζ (Nat.cast_pos.2 (Nat.pos_of_ne_zero hT))) (Real.logb_neg one_lt_two h0 h1))
  exact_mod_cast hn

end Steerability

end SafeAgents

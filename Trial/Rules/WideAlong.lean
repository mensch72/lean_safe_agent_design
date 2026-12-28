import Trial.Rules.WideProposalPlay
import Trial.Rules.WideOwnNumbers

/-!
# Means over a whole play, for a measurable behaviour

`WideOpen.along` is the expected end value of a play plus the expected sum of what is added at each
move (`Trial/Rules/WideProposalPlay.lean`). The behaviour of the robot may be only measurable here.

* `tame_along`: it is a bounded and measurable function of the start, if this holds for the
  behaviour, the end values and what is added.
* **`le_along`**: if a number falls by at most `c` in the mean at each move, then it falls by at
  most `rank · c` in the mean until the play ends.
* `levelL_mean_le`: the level that belongs to the mean of the lack of power is at most the mean of
  the levels, by Jensen's inequality. The rule reads the former. So a bound on what it reads is one
  on the level itself.
-/

namespace SafeAgents

open MeasureTheory WideGrid Constrained Set Filter

namespace WideOpen

variable {H A Ar J S Y : Type} [MeasurableSpace Y] {O : WideOpen H A Ar J S Y} [Fintype Ar]

/-- The expected sum of the opposite numbers is the opposite.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`: as in `WideOpen` (all but the instance
  implicit)
* `O`: the model (implicit)
* `[Fintype Ar]`: finitely many actions of the robot
* `law`: the chances of the landings per volume, for each state and action (implicit)
* `h`: they are 0 for landings at a state that is not of a lower rank
* `φ`: the robot's behaviour
* `last`: the end values
* `add`: what is added at each move
* `x`: the start

The result is an equality. -/
theorem along_neg {law : S → Ar → Y → ℝ}
    (h : ∀ x ∉ O.terminal, ∀ b z, O.rank x ≤ O.rank (O.next x z) → law x b z = 0)
    (φ : S → Ar → ℝ) (last : S → ℝ) (add : S → Ar → ℝ) (x : S) :
    O.along law φ (fun x => -last x) (fun x b => -add x b) x = -O.along law φ last add x := by
  induction hn : O.rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    subst hn
    rw [along_eq h, along_eq h φ last add]
    split_ifs with hx
    · rfl
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      have e : ∫ z, law x b z * O.along law φ (fun x => -last x) (fun x b => -add x b)
          (O.next x z) ∂O.vol x =
            -∫ z, law x b z * O.along law φ last add (O.next x z) ∂O.vol x := by
        rw [← integral_neg]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        show law x b z * _ = -(law x b z * _)
        rcases lt_or_ge (O.rank (O.next x z)) (O.rank x) with hz | hz
        · rw [ih _ hz _ rfl, mul_neg]
        · rw [h x hx b z hz, zero_mul, zero_mul, neg_zero]
      rw [e]
      ring

variable [TopologicalSpace J] [TopologicalSpace S] [CompactSpace S] [MeasurableSpace S]
  [TopologicalSpace.PseudoMetrizableSpace S] [BorelSpace S] [PseudoMetricSpace Y] [CompactSpace Y]
  [BorelSpace Y]

/-- **Expected sums over a play are bounded and measurable** in the start.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`: as in `WideOpen` (all but the instance
  implicit)
* `[TopologicalSpace S]`, `[CompactSpace S]`, `[TopologicalSpace.PseudoMetrizableSpace S]`: the
  states form a compact space that has a metric
* `[MeasurableSpace S]`, `[BorelSpace S]`: the measurable sets of states are the Borel sets
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `O`: the model (implicit)
* `[Fintype Ar]`: finitely many actions of the robot
* `[TopologicalSpace J]`: nearness of ways to aim
* `[BorelSpace Y]`: the measurable sets of landings are the Borel sets
* `hO`: the conditions on the model
* `law`: the chances of the landings per volume, for each state and action (implicit)
* `hlaw`: they are continuous in the state and the landing
* `h`: they are 0 for landings at a state that is not of a lower rank
* `φ`, `hφ`: the robot's behaviour; it is bounded and measurable
* `last`, `hlast`: the end values; they are bounded and measurable
* `add`, `hadd`: what is added at each move; it is bounded and measurable

The result says that a function is bounded and measurable. -/
theorem tame_along (hO : O.Ok) {law : S → Ar → Y → ℝ}
    (hlaw : ∀ b, Continuous fun p : S × Y => law p.1 b p.2)
    (h : ∀ x ∉ O.terminal, ∀ b z, O.rank x ≤ O.rank (O.next x z) → law x b z = 0)
    {φ : S → Ar → ℝ} (hφ : ∀ b, Tame univ fun x => φ x b) {last : S → ℝ} (hlast : Tame univ last)
    {add : S → Ar → ℝ} (hadd : ∀ b, Tame univ fun x => add x b) :
    Tame univ (O.along law φ last add) := by
  classical
  obtain ⟨K, hK⟩ := hO.rank_lt
  let F : S → (S → ℝ) → ℝ := fun x v => if x ∈ O.terminal then last x else
    ∑ b, φ x b * (add x b + ∫ z, law x b z * v (O.next x z) ∂O.vol x)
  have hloc : RankLocal O.rank F := fun x v v' hv => by
    show ite _ _ _ = ite _ _ _
    split_ifs with hx
    · rfl
    · refine Finset.sum_congr rfl fun b _ => congrArg (φ x b * ·) (congrArg (add x b + ·)
        (integral_congr_ae (Eventually.of_forall fun z => ?_)))
      show law x b z * _ = law x b z * _
      rcases lt_or_ge (O.rank (O.next x z)) (O.rank x) with hz | hz
      · rw [hv _ hz]
      · rw [h x hx b z hz, zero_mul, zero_mul]
  have h1 : ∀ n, Tame univ ((fun (u : S → ℝ) x => F x u)^[n] fun _ => 0) := fun n => by
    induction n with
    | zero => exact Tame.of_continuous continuous_const _
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      refine Tame.ite hO.end_meas (subset_univ _) hlast ?_
      refine tame_comp (κ := Ar ⊕ Ar ⊕ Ar) (g := fun v => ∑ b, v (.inl b) *
        (v (.inr (.inl b)) + v (.inr (.inr b)))) (by fun_prop) (f := Sum.elim (fun b x => φ x b)
          (Sum.elim (fun b x => add x b) fun b x => ∫ z, law x b z *
            ((fun (u : S → ℝ) x => F x u)^[n] fun _ => 0) (O.next x z) ∂O.vol x)) ?_
      rintro (b | b | b)
      exacts [hφ b, hadd b, hO.lands.tame_integral (hlaw b) ih]
  have h2 : (fun (u : S → ℝ) x => F x u)^[K] (fun _ => 0) = O.along law φ last add :=
    funext fun x => iterate_eq_of_rankLocal hloc (fun x => along_eq h φ last add x) (fun _ => 0) K x
      (hK x)
  rw [← h2]
  exact h1 K

/-- **A number that falls by at most `c` in the mean at each move falls by at most `rank · c` in the
mean until the play ends.**

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`: as in `WideOpen` (all but the instance
  implicit)
* `[TopologicalSpace S]`, `[CompactSpace S]`, `[TopologicalSpace.PseudoMetrizableSpace S]`: the
  states form a compact space that has a metric
* `[MeasurableSpace S]`, `[BorelSpace S]`: the measurable sets of states are the Borel sets
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `O`: the model (implicit)
* `[TopologicalSpace J]`: nearness of ways to aim
* `[BorelSpace Y]`: the measurable sets of landings are the Borel sets
* `hO`: the conditions on the model
* `φ`, `hφ`, `hφm`: the robot's behaviour; it is measurable
* `V`, `hV`: the number at each state; it is bounded and measurable
* `c`, `hc`, `hadd`: how much it falls in the mean at each move, at most; it is not negative
* `add`, `h`: how much it falls in the mean after each action, at most
* `x`: the start

The result is an inequality. -/
theorem le_along [Nonempty Ar] (hO : O.Ok) {φ : S → Ar → ℝ} (hφ : IsBehaviour φ)
    (hφm : ∀ b, Measurable fun x => φ x b) {V : S → ℝ} (hV : Tame univ V) {c : ℝ} (hc : 0 ≤ c)
    {add : S → Ar → ℝ} (h : ∀ x ∉ O.terminal, ∀ b,
      V x ≤ add x b + ∫ z, O.move b x z * V (O.next x z) ∂O.vol x)
    (hadd : ∀ x ∉ O.terminal, ∑ b, φ x b * add x b ≤ c) (x : S) :
    V x ≤ O.along (fun x b => O.move b x) φ V (fun _ _ => 0) x + O.rank x * c := by
  have hle : ∀ x b, |φ x b| ≤ 1 := fun x b => by
    rw [abs_of_nonneg (hφ.nonneg x b), ← hφ.sum_one x]
    exact Finset.single_le_sum (fun b _ => hφ.nonneg x b) (Finset.mem_univ b)
  have hA := tame_along (law := fun x b => O.move b x) hO (fun b => hO.move_cont b)
    (fun x hx b z hz => hO.move_rank b x hx z hz) (φ := φ)
    (fun b => ⟨⟨1, fun x => hle x b⟩, hφm b, fun x hx => absurd (mem_univ x) hx⟩) hV
      (add := fun _ _ => 0) fun b => Tame.of_continuous continuous_const _
  set W := O.along (fun x b => O.move b x) φ V (fun _ _ => 0) with hW
  have hWx := fun x => along_eq (fun x hx b z hz => hO.move_rank b x hx z hz) φ V
    (fun _ _ => 0) x (O := O) (law := fun x b => O.move b x)
  rw [← hW] at hWx
  induction hn : O.rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    subst hn
    rw [hWx]
    split_ifs with hx
    · exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hc)
    · have hrank : (1 : ℝ) ≤ O.rank x := Nat.one_le_cast.2 (rank_pos hO.fits hx)
      have hint : ∀ {v : S → ℝ}, Tame univ v → ∀ b,
          Integrable (fun z => O.move b x z * v (O.next x z)) (O.vol x) := fun {v} hv b => by
        obtain ⟨M, hM⟩ := hv.bdd
        exact (hO.fits _ hφ).move_int b x |>.mul_bdd (c := M)
          (hv.meas.comp (hO.lands.next_meas x)).aestronglyMeasurable
            (Eventually.of_forall fun z => hM _)
      have h1 : ∀ b, ∫ z, O.move b x z * V (O.next x z) ∂O.vol x ≤
          ∫ z, O.move b x z * W (O.next x z) ∂O.vol x + (O.rank x - 1) * c := fun b => by
        have h2 : ∫ z, O.move b x z * ((O.rank x - 1) * c) ∂O.vol x = (O.rank x - 1) * c := by
          rw [integral_mul_const, hO.move_prob b x hx, one_mul]
        have h3 : Integrable (O.move b x) (O.vol x) := (hO.fits _ hφ).move_int b x
        rw [← h2, ← integral_add (hint hA b) (h3.mul_const _)]
        refine integral_mono (hint hV b) ((hint hA b).add (h3.mul_const _)) fun z => ?_
        show O.move b x z * _ ≤ O.move b x z * _ + O.move b x z * _
        rw [← mul_add]
        rcases lt_or_ge (O.rank (O.next x z)) (O.rank x) with hz | hz
        · refine mul_le_mul_of_nonneg_left ((ih _ hz _ rfl).trans ?_) (hO.move_nonneg b x z)
          have h4 : (O.rank (O.next x z) : ℝ) ≤ O.rank x - 1 := by
            have : (O.rank (O.next x z) : ℝ) + 1 ≤ O.rank x := by exact_mod_cast hz
            linarith
          linarith [mul_le_mul_of_nonneg_right h4 hc]
        · rw [hO.move_rank b x hx z hz, zero_mul, zero_mul]
      calc V x = ∑ b, φ x b * V x := by rw [← Finset.sum_mul, hφ.sum_one, one_mul]
        _ ≤ ∑ b, φ x b * (add x b + (∫ z, O.move b x z * W (O.next x z) ∂O.vol x +
              (O.rank x - 1) * c)) := Finset.sum_le_sum fun b _ =>
            mul_le_mul_of_nonneg_left ((h x hx b).trans (add_le_add_right (h1 b) _)) (hφ.nonneg x b)
        _ = ∑ b, φ x b * add x b + ∑ b, φ x b * (0 + ∫ z, O.move b x z *
              W (O.next x z) ∂O.vol x) + (O.rank x - 1) * c := by
            simp only [mul_add, Finset.sum_add_distrib, zero_add]
            rw [← Finset.sum_mul, hφ.sum_one, one_mul]
            ring
        _ ≤ _ := by linarith [hadd x hx]

omit [TopologicalSpace.PseudoMetrizableSpace S] [BorelSpace S] in
/-- **The level of the mean is at most the mean of the levels**: Jensen's inequality for the
logarithm.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`: as in `WideOpen` (all but the instance
  implicit)
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `[TopologicalSpace S]`, `[CompactSpace S]`: the states form a compact space
* `O`: the model (implicit)
* `[Fintype Ar]`: finitely many actions of the robot
* `[TopologicalSpace J]`: nearness of ways to aim
* `[MeasurableSpace S]`: the sets of states that have a measure
* `[BorelSpace Y]`: the measurable sets of landings are the Borel sets
* `hO`: the conditions on the model
* `η`, `hη`: the parameter of the level; it is positive
* `v`, `hv`: the lack of power at each state; it is bounded and measurable
* `c`, `hc`, `hcv`: a positive number that it does not fall below
* `b`: the robot's action
* `x`, `hx`: a state where the model goes on

The result is an inequality. -/
theorem levelL_mean_le (hO : O.Ok) {η : ℝ} (hη : 0 < η) {v : S → ℝ} (hv : Tame univ v) {c : ℝ}
    (hc : 0 < c) (hcv : ∀ x, c ≤ v x) (b : Ar) {x : S} (hx : x ∉ O.terminal) :
    levelL η (∫ z, O.move b x z * v (O.next x z) ∂O.vol x) ≤
      ∫ z, O.move b x z * levelL η (v (O.next x z)) ∂O.vol x := by
  classical
  obtain ⟨M, hM⟩ := hv.bdd
  have hmove : Integrable (O.move b x) (O.vol x) :=
    (hO.fits _ (isBehaviour_single (S := S) b)).move_int b x
  have ha : c ≤ ∫ z, O.move b x z * v (O.next x z) ∂O.vol x :=
    WideModel.le_mean_move (hO.under_one b) b hx (hv.meas.comp (hO.lands.next_meas x))
      (fun z => hM _) fun z _ => hcv _
  have h1 : Integrable (fun z => O.move b x z * v (O.next x z)) (O.vol x) :=
    WideProposal.integrable_next hO hmove hv
  have h2 : Integrable (fun z => O.move b x z * levelL η (v (O.next x z))) (O.vol x) :=
    WideProposal.integrable_next hO hmove (WideRule.levelL_tame η hv hc hcv)
  set a := ∫ z, O.move b x z * v (O.next x z) ∂O.vol x with hadef
  have ha0 : 0 < a := hc.trans_le ha
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h3 : ∀ t : ℝ, 0 < t → levelL η a + 1 / (η * Real.log 2) -
      1 / (η * Real.log 2) / a * t ≤ levelL η t := fun t ht => by
    have h4 := Real.log_le_sub_one_of_pos (div_pos ht ha0)
    rw [Real.log_div ht.ne' ha0.ne'] at h4
    have h5 : levelL η t - (levelL η a + 1 / (η * Real.log 2) -
        1 / (η * Real.log 2) / a * t) =
          1 / (η * Real.log 2) * (t / a - 1 - (Real.log t - Real.log a)) := by
      unfold levelL Real.logb
      field_simp
      ring
    have h6 : 0 ≤ 1 / (η * Real.log 2) * (t / a - 1 - (Real.log t - Real.log a)) :=
      mul_nonneg (by positivity) (by linarith)
    linarith
  have h7 : ∫ z, (O.move b x z * (levelL η a + 1 / (η * Real.log 2)) -
      1 / (η * Real.log 2) / a * (O.move b x z * v (O.next x z))) ∂O.vol x = levelL η a := by
    rw [integral_sub (hmove.mul_const _) (h1.const_mul _), integral_mul_const, integral_const_mul,
      hO.move_prob b x hx, ← hadef, one_mul, div_mul_cancel₀ _ ha0.ne']
    ring
  rw [← h7]
  refine integral_mono ((hmove.mul_const _).sub (h1.const_mul _)) h2 fun z => ?_
  show O.move b x z * _ - _ * (O.move b x z * _) ≤ O.move b x z * _
  have h8 := mul_le_mul_of_nonneg_left (h3 _ (hc.trans_le (hcv (O.next x z))))
    (hO.move_nonneg b x z)
  linarith

end WideOpen

end SafeAgents

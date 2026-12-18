import SafeAgents.Power.Axioms.SMFirstIP

/-!
# The power form of the inner function on the SemiMarkov domain: a zero individual power

The claims `FindingI6aPowerSM` and `FindingI6dPowerSM` of `Trial/Power/SemiMarkovReadings.lean`
(step Y6 of `notes/phase-a-g-semimarkov.md`) conclude from the sum form (A-I) `I = F(Σ f(C))`
(`SMIPSumForm`) and (I6a) or (I6d) that `f` is a power on `[0, 1]`.  The sum form asks `f`
continuous with `f 0 = 0`, and `F` continuous and strictly increasing on the positive reals
only: it does not ask `f` increasing.  So `f x = −(x − x²)²`, which is not positive, with
`F z = max z 0`, gives the zero individual power, for which (I6a) and (I6d) hold emptily (their
premise compares two powers strictly).  This file has the objects and the facts that the trial
file needs.

## What is here

* `SMLeak.zeroI`, `SMLeak.negSq`, `SMLeak.posPart`: the zero individual power, the inner and the
  outer function.
* `SMLeak.smIPSumForm_zeroI`: the zero power has the sum form with `negSq` and `posPart`, for
  every capability object.
* `SMLeak.axiomI6aSM_zeroI`, `SMLeak.axiomI6dSM_zeroI`: (I6a) and (I6d) hold for it.
* `SMLeak.not_power_negSq`: `negSq` is no power on `[0, 1]`.
* `SMLeak.capv_fixed`, `SMLeak.realise_single`: the gadget of `SMFirstIP.lean` with a fixed wait
  `d` realises the profile `{e^{−d}}` for `levelCEndGAC 1`, so every `{y}` with `y ∈ (0, 1]`.
-/

namespace SafeAgents

namespace SMLeak

open SMGadget (Mv)

/-- **the zero individual power**: 0 everywhere, with the rule of `levelCEndGAC 1`.

It has no parameters; the result is an object of the individual power over ℝ. -/
noncomputable def zeroI : IPObject ℝ where
  rule := (levelCEndGAC 1).rule
  val := fun {_ _ _ _} _ _ _ _ _ => 0

/-- **the inner function of the counter-model**: `x ↦ −(x − x²)²`, continuous, 0 at 0 and at 1,
nowhere positive.

* `x`: the argument

The result is `−(x − x²)²`. -/
def negSq (x : ℝ) : ℝ := -(x - x ^ 2) ^ 2

/-- **the outer function of the counter-model**: `z ↦ max z 0`, continuous, and strictly
increasing on the positive reals.

* `z`: the argument

The result is `max z 0`. -/
noncomputable def posPart (z : ℝ) : ℝ := max z 0

/-- **The zero power has the sum form** with the inner function `negSq` and the outer function
`posPart`, for every capability object: a sum of values of `negSq` is not positive.

* `C`: the capability object

The result is `SMIPSumForm C zeroI negSq posPart`. -/
theorem smIPSumForm_zeroI (C : GACObject ℝ) : SMIPSumForm C zeroI negSq posPart := by
  refine ⟨(by fun_prop : Continuous fun x : ℝ => -(x - x ^ 2) ^ 2).continuousOn,
    by norm_num [negSq], (continuous_id.max continuous_const).continuousOn, ?_, ?_⟩
  · intro a ha b hb hab
    simp only [posPart, max_eq_left (Set.mem_Ioi.1 ha).le, max_eq_left (Set.mem_Ioi.1 hb).le]
    exact hab
  · rintro m v ⟨σ, h, x, goals, tg, vol, -, -, -, -, -, -, rfl⟩
    have hs : (m.map negSq).sum ≤ 0 := by
      have := Multiset.sum_map_le_sum_map (s := m) negSq (fun _ => (0 : ℝ))
        fun a _ => neg_nonpos.2 (sq_nonneg (a - a ^ 2))
      simpa using this
    exact (max_eq_right hs).symm

/-- **(I6a) holds for the zero power**, for every capability object: its premise compares two
powers strictly, which are both 0.

* `C`: the capability object

The result is `AxiomI6aSM C zeroI`. -/
theorem axiomI6aSM_zeroI (C : GACObject ℝ) : AxiomI6aSM C zeroI := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hlt
  exact (lt_irrefl (0 : ℝ) hlt).elim

/-- **(I6d) holds for the zero power**: its premise compares two powers strictly, which are
both 0.

It has no parameters; the result is `AxiomI6dSM zeroI`. -/
theorem axiomI6dSM_zeroI : AxiomI6dSM zeroI := by
  unfold AxiomI6dSM AxiomI6D
  intros
  rename_i hlt
  exact (lt_irrefl (0 : ℝ) hlt).elim

/-- **`negSq` is no power on `[0, 1]`**: a power `α x^ζ` with `negSq 1 = 0` has `α = 0`, but
`negSq (1/2) = −1/16`.

It has no parameters; the result is that no `α` and `ζ > 0` give `negSq x = α x^ζ` on
`[0, 1]`. -/
theorem not_power_negSq :
    ¬ ∃ α ζ : ℝ, 0 < ζ ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, negSq x = α * x ^ ζ := by
  rintro ⟨α, ζ, -, h⟩
  have hα : α = 0 := by
    have h1 := h 1 ⟨zero_le_one, le_rfl⟩
    rw [Real.one_rpow, mul_one] at h1
    norm_num [negSq] at h1
    linarith
  have h2 := h (1 / 2) ⟨by norm_num, by norm_num⟩
  rw [hα, zero_mul] at h2
  norm_num [negSq] at h2

/-- **The capability of `levelCEndGAC 1` in the gadget with a fixed wait**: the goal `none` at
`root` is hit after the wait `d` on every play, so its capability is `e^{−d}`.

* `d`: the duration of the wait
* `p`: the probability of `hit`

The result is `(sit 0 (WaitLaw.fixed d) p).capv (levelCEndGAC 1) human none root = e^{−d}`. -/
theorem capv_fixed (d p : ℝ) :
    (sit 0 (WaitLaw.fixed d) p).capv (levelCEndGAC 1) Mv.human none St.root =
      Real.exp (-d) := by
  have hx : ¬ ∃ m, (world (WaitLaw.fixed d) p).IsMove m ∧
      (world (WaitLaw.fixed d) p).wp m.e m.y = false ∧ m.dst = St.root := by
    rintro ⟨m, -, hw, -⟩
    simp [world] at hw
  simp only [SemiMarkovSit.capv, levelCEndGAC, hx, ↓reduceIte]
  rw [cap_none_weight]
  simp only [levelCEndWeight, world, levelCEnd_discount_fixed, expFactor, one_mul]
  ring

/-- **The gadget realises every profile `{y}` with `y ∈ (0, 1]` for `levelCEndGAC 1`**, with
the fixed wait `−ln y`.

* `I`: the individual power object
* `y`: the entry (implicit)
* `hy0`: `0 < y`
* `hy1`: `y ≤ 1`

The result is `∃ v, SMIPAt (levelCEndGAC 1) I {y} v`. -/
theorem realise_single (I : IPObject ℝ) {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    ∃ v, SMIPAt (levelCEndGAC 1) I {y} v := by
  have hd : 0 ≤ -Real.log y := neg_nonneg.2 (Real.log_nonpos hy0.le hy1)
  refine ⟨_, sit 0 (WaitLaw.fixed (-Real.log y)) 1, Mv.human, St.root, goals 0, target,
    fun _ => 1, sit_adm 0 (fixed_wf hd) ⟨zero_le_one, le_rfl⟩, List.mem_singleton_self _, rfl,
    goals_nodup 0, rfl, ?_, rfl⟩
  have hg : goals 0 = [none] := by simp [goals]
  rw [hg, List.map_singleton, capv_fixed, neg_neg, Real.exp_log hy0]
  rfl

end SMLeak

end SafeAgents

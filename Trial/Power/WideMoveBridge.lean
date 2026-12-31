import Trial.Power.WideMoveAlgebra
import Trial.Rules.WideOwnPick

/-!
# A `WideRule` and a `WideOwn` for the stay-inclusive Move rule

The continuum Move rule `WideModel.widePiMove` rewritten in the notation of the general
own-reference rules (`Trial/Rules/WideRule.lean`, `Trial/Rules/WideOwn.lean`): the base-two
exponential law, the two means for the stay and its continuation, and the present lack read from
the present levels.  This is the algebraic starting point for the existence of a picked behaviour
through `Trial/Rules/WideOwnPick.lean` (`exists_picksOwn`); no existence argument is carried out
here and no axiom is added.

* `expLaw_log_two_mul_softRule`, `widePiMove_eq_expLaw`: the base-two soft rule in `expLaw` form.
* `rule`: the `WideRule` with `D = Unit`, `E = Empty` and `I = Bool × Ar` (stay, continuation).
* `own`: the `WideOwn` whose `own` is the present lack from the present levels and whose
  criterion is the power of all.
* `mean_false_eq_stayPart`, `own_eq_lowFor`, `numbers_inl`: the first mean is the discounted
  stay, the own field is `lowFor` on the player levels, and the metric numbers are
  `WideOpen.numbers`.
-/

namespace SafeAgents.WideMoveBridge

open MeasureTheory Constrained

/-- The exponential law with score `log 2 * (β * Q)` is the base-two soft rule. -/
theorem expLaw_log_two_mul_softRule {Ar : Type} [Fintype Ar] (β : ℝ) (Q : Ar → ℝ) (b : Ar) :
    expLaw Finset.univ (fun a => Real.log 2 * (β * Q a)) b =
      softRule Finset.univ β Q b := by
  classical
  rw [expLaw_of (Finset.mem_univ b)]
  unfold softRule
  rw [ite_eq_left (Finset.mem_univ b)]
  have e : ∀ a : Ar, Real.exp (Real.log 2 * (β * Q a)) = (2 : ℝ) ^ (β * Q a) :=
    fun a => (Real.rpow_def_of_pos two_pos _).symm
  rw [e b, Finset.sum_congr rfl fun a _ => e a]

/-- `widePiMove` is the generic exponential law of its logarithmic scores. -/
theorem widePiMove_eq_expLaw {H A Ar J S Y : Type} [MeasurableSpace Y]
    (W : WideModel H A Ar J S Y) [Fintype H] [Fintype A] [Fintype Ar]
    (m : MetricPar) (Vbar : H → S → ℝ) (VLbar : S → ℝ) (x : S) :
    W.widePiMove m Vbar VLbar x =
      expLaw Finset.univ (fun b => Real.log 2 * (m.β * W.wideQMove m Vbar VLbar x b)) := by
  funext b
  exact (expLaw_log_two_mul_softRule m.β (W.wideQMove m Vbar VLbar x) b).symm

/-- The two-component rule used to read a stay and its continuation separately. -/
noncomputable def rule {H A Ar J S Y : Type} [MeasurableSpace Y]
    (O : WideOpen H A Ar J S Y) (m : MetricPar) [Fintype Ar] :
    WideRule H A Ar J S Y Empty Unit (Bool × Ar) where
  model := O
  stop := fun e => Empty.elim e
  last := fun e => Empty.elim e
  held := fun _ _ => 0
  dens
    | (_, b), x, z => O.move b x z
  weigh
    | (false, b), x, z => stayExp m.ωr (O.dur b x z)
    | (true, b), x, z => expFactor m.ωr (O.dur b x z)
  read
    | (false, _), _ => 1
    | (true, _), lv => (2 : ℝ) ^ (-(m.η * lv (.inl none)))
  step := fun e => Empty.elim e
  score d μ _ b := Real.log 2 * (m.β * levelL m.η (d () * μ (false, b) + μ (true, b)))

/-- The present lack and the present-power criterion for the two-component rule. -/
noncomputable def own {H A Ar J S Y : Type} [MeasurableSpace Y]
    (O : WideOpen H A Ar J S Y) (m : MetricPar) [Fintype H] :
    WideOwn H S Empty Unit where
  own x w := fun _ => (2 : ℝ) ^ (-(m.η * levelP m.ξ O.humans
    (fun h => w (.inl (some h)))))
  crit := [fun w => levelP m.ξ O.humans (fun h => w (.inl (some h)))]

variable {H A Ar J S Y : Type} [MeasurableSpace Y]
  (O : WideOpen H A Ar J S Y) (m : MetricPar) [Fintype Ar] [Fintype H]

theorem rule_dens (i : Bool × Ar) (x : S) (z : Y) :
    (rule O m).dens i x z = O.move i.2 x z := rfl

theorem rule_weigh_false (b : Ar) (x : S) (z : Y) :
    (rule O m).weigh (false, b) x z = stayExp m.ωr (O.dur b x z) := rfl

theorem rule_read_false (b : Ar) (lv : Option H ⊕ Empty → ℝ) :
    (rule O m).read (false, b) lv = 1 := rfl

/-- The first component is exactly the discounted-stay part. -/
theorem mean_false_eq_stayPart [Fintype A] (p : Y → Y)
    (u : (Option H ⊕ Empty) × S → ℝ) (x : S) (b : Ar) :
    (rule O m).mean m p u x (false, b) =
      ∫ z, O.move b x z * stayExp m.ωr (O.dur b x (p z)) ∂O.vol x := by
  unfold WideRule.mean
  apply integral_congr_ae
  filter_upwards [] with z
  rw [rule_dens, rule_weigh_false, rule_read_false, mul_one]

/-- The present own field is `lowFor` when its input contains the player levels. -/
theorem own_eq_lowFor [Fintype A] (x : S) (v : H → ℝ)
    (w : Option H ⊕ Empty → ℝ) (hw : ∀ h, w (.inl (some h)) = levelI m.ζ (v h)) :
    (own O m).own x w () = O.lowFor m v := by
  show (2 : ℝ) ^ (-(m.η * levelP m.ξ O.humans (fun h => w (.inl (some h))))) =
    (2 : ℝ) ^ (-(m.η * levelP m.ξ O.humans (fun h => levelI m.ζ (v h))))
  rw [show (fun h => w (.inl (some h))) = (fun h => levelI m.ζ (v h)) from funext hw]

/-- The metric part of the general numbers is the original `WideOpen.numbers`. -/
theorem numbers_inl [Fintype A] (Vbar : H → S → ℝ) (VLbar : S → ℝ)
    (φ : S → Ar → ℝ) (k : Option H) (x : S) :
    (rule O m).numbers m Vbar VLbar φ (.inl k, x) = O.numbers m Vbar VLbar φ (k, x) := by
  rfl

end SafeAgents.WideMoveBridge

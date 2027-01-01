import Trial.Power.WideMoveLawInvariant

/-!
# Law-invariant present power without a positivity assumption on `ζ`

The generic congruence lemmas for `wideV` use `0 < m.ζ`.  The rank recursion for a
law-invariant present power does not need those count congruences: its invariance
hypothesis already supplies every equality of present powers used in the recursion.
This file proves the corresponding `wideVL` and `wideQMove` congruences directly,
and hence obtains update continuity and `FollowsMove` existence with no hypothesis
on `m.ζ`.  At `m.ζ = 0`, `levelI` is identically zero, so the invariance hypothesis
is automatic for arbitrary behaviours.
-/

namespace SafeAgents.WideOpen.LawInvariantMove.NoZeta

open MeasureTheory Constrained

variable {H A Ar J S Y : Type} [MeasurableSpace Y]
variable (O : WideOpen H A Ar J S Y) [Fintype Ar] [Fintype H] [Fintype A]

/-- The count of powerlessness agrees when the behaviours agree at the present state
and at all lower ranks, assuming only law-invariance of present power.  In particular,
no positivity or nonzero assumption on `ζ` is needed. -/
theorem wideVL_congr_now_of_presentPowerInvariant
    {m : MetricPar} {Vbar : H → S → ℝ} {VLbar : S → ℝ}
    {p p' : S → Ar → ℝ}
    (hInv : PresentPowerInvariant O m Vbar) (hO : O.Fits)
    (hp : IsBehaviour p) (hp' : IsBehaviour p') (x : S)
    (hl : ∀ y, O.rank y < O.rank x → p y = p' y)
    (hnow : p x = p' x) :
    (O.under p).wideVL m Vbar VLbar x =
      (O.under p').wideVL m Vbar VLbar x := by
  have key : ∀ n, ∀ x : S, O.rank x = n →
      (∀ y, O.rank y < O.rank x → p y = p' y) →
      p x = p' x →
      (O.under p).wideVL m Vbar VLbar x =
        (O.under p').wideVL m Vbar VLbar x := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hxr hl hnow
      subst hxr
      by_cases hx : x ∈ O.terminal
      · rw [WideModel.wideVL_end (hO p hp) Vbar VLbar hx,
          WideModel.wideVL_end (hO p' hp') Vbar VLbar hx]
      · rw [WideModel.wideVL_move (hO p hp) Vbar VLbar hx,
          WideModel.wideVL_move (hO p' hp') Vbar VLbar hx]
        have hP : (O.under p).wideP m Vbar x = (O.under p').wideP m Vbar x :=
          hInv p p' hp hp' x hl
        have hlow : (O.under p).wideLow m Vbar x = (O.under p').wideLow m Vbar x := by
          simp only [WideModel.wideLow, hP]
        show ∑ b, (O.under p).robot x b * (O.under p).withStay m
            ((O.under p).wideLow m Vbar x) ((O.under p).wideVL m Vbar VLbar) b x =
          ∑ b, (O.under p').robot x b * (O.under p').withStay m
            ((O.under p').wideLow m Vbar x) ((O.under p').wideVL m Vbar VLbar) b x
        have hrob : (O.under p).robot x = (O.under p').robot x := hnow
        rw [hlow, hrob]
        refine Finset.sum_congr rfl fun b _ => congrArg (p' x b * ·) ?_
        simp only [WideModel.withStay]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        dsimp only
        change (O.under p').move b x y *
            (stayExp m.ωr (O.dur b x y) * (O.under p').wideLow m Vbar x +
              expFactor m.ωr (O.dur b x y) *
                (O.under p).wideVL m Vbar VLbar (O.next x y)) =
          (O.under p').move b x y *
            (stayExp m.ωr (O.dur b x y) * (O.under p').wideLow m Vbar x +
              expFactor m.ωr (O.dur b x y) *
                (O.under p').wideVL m Vbar VLbar (O.next x y))
        by_cases hy : O.rank (O.next x y) < O.rank x
        · rw [ih (O.rank (O.next x y)) hy (O.next x y) rfl
            (fun z hz => hl z (hz.trans hy)) (hl _ hy)]
        · have hy' : O.rank x ≤ O.rank (O.next x y) := Nat.le_of_not_gt hy
          rw [(hO p' hp').move_rank b x hx y hy', zero_mul, zero_mul]
  exact key (O.rank x) x rfl hl hnow

/-- A law-invariant present power determines the Move value from the strictly
lower-rank choices alone.  This is the no-`ζ`-hypothesis version of
`wideQMove_congr_now`. -/
theorem wideQMove_congr_now_of_presentPowerInvariant
    {m : MetricPar} {Vbar : H → S → ℝ} {VLbar : S → ℝ}
    {p p' : S → Ar → ℝ}
    (hInv : PresentPowerInvariant O m Vbar) (hO : O.Fits)
    (hp : IsBehaviour p) (hp' : IsBehaviour p') {x : S} (hx : x ∉ O.terminal)
    (hl : ∀ y, O.rank y < O.rank x → p y = p' y) (b : Ar) :
    (O.under p).wideQMove m Vbar VLbar x b =
      (O.under p').wideQMove m Vbar VLbar x b := by
  simp only [WideModel.wideQMove]
  apply congrArg (levelL m.η)
  simp only [WideModel.withStay]
  have hP : (O.under p).wideP m Vbar x = (O.under p').wideP m Vbar x :=
    hInv p p' hp hp' x hl
  have hlow : (O.under p).wideLow m Vbar x = (O.under p').wideLow m Vbar x := by
    simp only [WideModel.wideLow, hP]
  rw [hlow]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  change (O.under p').move b x y *
      (stayExp m.ωr (O.dur b x y) * (O.under p').wideLow m Vbar x +
        expFactor m.ωr (O.dur b x y) *
          (O.under p).wideVL m Vbar VLbar (O.next x y)) =
    (O.under p').move b x y *
      (stayExp m.ωr (O.dur b x y) * (O.under p').wideLow m Vbar x +
        expFactor m.ωr (O.dur b x y) *
          (O.under p').wideVL m Vbar VLbar (O.next x y))
  by_cases hy : O.rank (O.next x y) < O.rank x
  · have hlower : ∀ z, O.rank z < O.rank (O.next x y) → p z = p' z :=
      fun z hz => hl z (hz.trans hy)
    rw [wideVL_congr_now_of_presentPowerInvariant O hInv hO hp hp'
      (O.next x y) hlower (hl _ hy)]
  · have hy' : O.rank x ≤ O.rank (O.next x y) := Nat.le_of_not_gt hy
    rw [(hO p' hp').move_rank b x hx y hy', zero_mul, zero_mul]

/-- Under law-invariant present power, a one-state law update leaves every Move
value unchanged, without any assumption on `ζ`. -/
theorem wideQMove_update_eq_of_presentPowerInvariant_no_zeta [DecidableEq S]
    {m : MetricPar} {Vbar : H → S → ℝ} {VLbar : S → ℝ}
    (hInv : PresentPowerInvariant O m Vbar) (hO : O.Fits)
    {p : S → Ar → ℝ} (hp : IsBehaviour p) {x : S} (hx : x ∉ O.terminal)
    {q : Ar → ℝ} (hq : q ∈ lawsOn (Finset.univ.toList : List Ar)) (b : Ar) :
    (O.under p).wideQMove m Vbar VLbar x b =
      (O.under (Function.update p x q)).wideQMove m Vbar VLbar x b := by
  classical
  have hp' : IsBehaviour (Function.update p x q) := isBehaviour_update_of_lawsOn hp hq
  have hlower : ∀ y, O.rank y < O.rank x → p y = Function.update p x q y := by
    intro y hy
    have hyx : y ≠ x := by
      intro e
      subst y
      exact Nat.lt_irrefl _ hy
    rw [Function.update_of_ne hyx]
  exact wideQMove_congr_now_of_presentPowerInvariant O hInv hO hp hp' hx hlower b

/-- The exact arbitrary-behaviour update-continuity hypothesis follows from
law-invariant present power alone; the map is constant on the law simplex. -/
theorem wideQMove_contOn_of_presentPowerInvariant_no_zeta [DecidableEq S]
    {m : MetricPar} {Vbar : H → S → ℝ} {VLbar : S → ℝ}
    (hInv : PresentPowerInvariant O m Vbar) (hO : O.Fits)
    {p : S → Ar → ℝ} (hp : IsBehaviour p) {x : S} (hx : x ∉ O.terminal) (b : Ar) :
    ContinuousOn (fun q => (O.under (Function.update p x q)).wideQMove m Vbar VLbar x b)
      (lawsOn Finset.univ.toList) := by
  classical
  let f : (Ar → ℝ) → ℝ := fun _ => (O.under p).wideQMove m Vbar VLbar x b
  let g : (Ar → ℝ) → ℝ := fun q =>
    (O.under (Function.update p x q)).wideQMove m Vbar VLbar x b
  have hc : ContinuousOn f (lawsOn (Finset.univ.toList : List Ar)) := continuousOn_const
  have heq : Set.EqOn g f (lawsOn (Finset.univ.toList : List Ar)) := by
    intro q hq
    exact (wideQMove_update_eq_of_presentPowerInvariant_no_zeta O hInv hO hp hx hq b).symm
  exact hc.congr heq

/-- The rank-recursive law-invariant witness follows `FollowsMove` without any
assumption on `ζ`. -/
theorem followsMove_invBehaviour_of_presentPowerInvariant_no_zeta [Nonempty Ar]
    {m : MetricPar} {Vbar : H → S → ℝ} {VLbar : S → ℝ}
    (hInv : PresentPowerInvariant O m Vbar) (hO : O.Fits) :
    O.FollowsMove m Vbar VLbar (invBehaviour O m Vbar VLbar) := by
  have hbeh := invBehaviour_isBehaviour O m Vbar VLbar
  refine ⟨hbeh, fun x hx b => ?_⟩
  rw [invBehaviour_eq_invStep O m Vbar VLbar x]
  have hcut : IsBehaviour (invCut O m x (invBehaviour O m Vbar VLbar)) :=
    invCut_isBehaviour O hbeh
  have hlower : ∀ y, O.rank y < O.rank x →
      invCut O m x (invBehaviour O m Vbar VLbar) y = invBehaviour O m Vbar VLbar y := by
    intro y hy
    simp only [invCut, hy, ite_true]
  have hQ : (O.under (invCut O m x (invBehaviour O m Vbar VLbar))).wideQMove m Vbar VLbar x =
      (O.under (invBehaviour O m Vbar VLbar)).wideQMove m Vbar VLbar x := by
    funext a
    exact wideQMove_congr_now_of_presentPowerInvariant O hInv hO hcut hbeh hx hlower a
  show softRule Finset.univ m.β
    ((O.under (invCut O m x (invBehaviour O m Vbar VLbar))).wideQMove m Vbar VLbar x) b = _
  rw [hQ]
  rfl

/-- Direct `FollowsMove` existence for arbitrary behaviours when present power is
law-invariant.  Neither measurability nor positivity of `ζ` is required. -/
theorem exists_followsMove_of_presentPowerInvariant_no_zeta [Nonempty Ar]
    {m : MetricPar} {Vbar : H → S → ℝ} {VLbar : S → ℝ}
    (hInv : PresentPowerInvariant O m Vbar) (hO : O.Fits) :
    ∃ φ, O.FollowsMove m Vbar VLbar φ :=
  ⟨invBehaviour O m Vbar VLbar,
    followsMove_invBehaviour_of_presentPowerInvariant_no_zeta O hInv hO⟩

/-- At `ζ = 0`, every individual level `levelI 0 V` is zero, so present power is
automatically independent of the behaviour and of all lower-rank choices. -/
theorem presentPowerInvariant_of_zeta_eq_zero {m : MetricPar} {Vbar : H → S → ℝ}
    (hζ : m.ζ = 0) : PresentPowerInvariant O m Vbar := by
  intro p p' _ _ _ _
  simp [WideModel.wideP, WideModel.wideI, levelI, hζ]
  rfl

/-- At `ζ = 0`, every arbitrary-behaviour one-state update map for `wideQMove`
is continuous, indeed constant on the law simplex. -/
theorem wideQMove_contOn_of_zeta_eq_zero [DecidableEq S]
    {m : MetricPar} {Vbar : H → S → ℝ} {VLbar : S → ℝ}
    (hζ : m.ζ = 0) (hO : O.Fits) {p : S → Ar → ℝ} (hp : IsBehaviour p)
    {x : S} (hx : x ∉ O.terminal) (b : Ar) :
    ContinuousOn (fun q => (O.under (Function.update p x q)).wideQMove m Vbar VLbar x b)
      (lawsOn Finset.univ.toList) :=
  wideQMove_contOn_of_presentPowerInvariant_no_zeta O
    (presentPowerInvariant_of_zeta_eq_zero O hζ) hO hp hx b

/-- **Direct existence at `ζ = 0`** for arbitrary finite state, action and landing
types and arbitrary terminal data.  No measurability, topology, continuity, or
positivity hypothesis is needed beyond `O.Fits`. -/
theorem exists_followsMove_of_zeta_eq_zero [Nonempty Ar]
    {m : MetricPar} (hζ : m.ζ = 0) (hO : O.Fits)
    (Vbar : H → S → ℝ) (VLbar : S → ℝ) :
    ∃ φ, O.FollowsMove m Vbar VLbar φ :=
  exists_followsMove_of_presentPowerInvariant_no_zeta O
    (presentPowerInvariant_of_zeta_eq_zero O hζ) hO

end SafeAgents.WideOpen.LawInvariantMove.NoZeta

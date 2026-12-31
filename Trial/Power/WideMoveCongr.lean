import Trial.Power.WideLoopLimit

/-!
# The continuum metric and Move value depend only on lower ranks and the present choice

If two behaviours of the robot agree at a state `x` and at every state of lower rank, then the
metric numbers at `x` agree, and so does the Move value `wideQMove` of each action.  The proofs
are inductions on the rank.  Where a landing leads to a state of at least the same rank, its
density and move chance vanish.
-/

namespace SafeAgents

open MeasureTheory

namespace WideOpen

variable {H A Ar J S Y : Type} [MeasurableSpace Y] {O : WideOpen H A Ar J S Y}
  [Fintype Ar] [Fintype H] [Fintype A] {m : MetricPar} {Vbar : H → S → ℝ} {VLbar : S → ℝ}
  {φ φ' : S → Ar → ℝ}

omit [Fintype H] in
/-- The chances per volume at a state agree when the behaviours agree there. -/
theorem countDens_congr_now (m : MetricPar) {x : S} (hnow : φ x = φ' x) (h : H) (y : Y) :
    (O.under φ).countDens m h x y = (O.under φ').countDens m h x y := by
  simp only [WideModel.countDens, WideModel.reach, WideOpen.under, hnow]

omit [Fintype H] in
/-- The counts at a state agree when the behaviours agree there and at every lower-rank state. -/
theorem wideV_congr_now (hO : O.Fits) (hζ : 0 < m.ζ)
    (hφ : IsBehaviour φ) (hφ' : IsBehaviour φ') (x : S)
    (hl : ∀ y, O.rank y < O.rank x → φ y = φ' y) (hnow : φ x = φ' x) (h : H) :
    (O.under φ).wideV m Vbar h x = (O.under φ').wideV m Vbar h x := by
  have key : ∀ n, ∀ x : S, O.rank x = n → (∀ y, O.rank y < O.rank x → φ y = φ' y) →
      φ x = φ' x → ∀ h,
      (O.under φ).wideV m Vbar h x = (O.under φ').wideV m Vbar h x := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hxr hl hnow h
      subst hxr
      by_cases hx : x ∈ O.terminal
      · rw [WideModel.wideV_end (hO φ hφ) hζ Vbar h hx,
          WideModel.wideV_end (hO φ' hφ') hζ Vbar h hx]
      · rw [WideModel.wideV_move (hO φ hφ) hζ Vbar h hx,
          WideModel.wideV_move (hO φ' hφ') hζ Vbar h hx]
        congr 1
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        dsimp only
        rw [countDens_congr_now m hnow h y]
        change (O.under φ').countDens m h x y * (O.under φ).wideV m Vbar h (O.next x y) =
          (O.under φ').countDens m h x y * (O.under φ').wideV m Vbar h (O.next x y)
        by_cases hy : O.rank (O.next x y) < O.rank x
        · rw [ih (O.rank (O.next x y)) hy (O.next x y) rfl
            (fun z hz => hl z (hz.trans hy)) (hl _ hy) h]
        · have hy' : O.rank x ≤ O.rank (O.next x y) := Nat.le_of_not_gt hy
          rw [WideModel.countDens_eq_zero (hO φ' hφ') hζ h hx hy', zero_mul, zero_mul]
  exact key (O.rank x) x rfl hl hnow h

/-- The power of all at a state agrees when the behaviours agree there and at every lower-rank
state. -/
theorem wideP_congr_now (hO : O.Fits) (hζ : 0 < m.ζ)
    (hφ : IsBehaviour φ) (hφ' : IsBehaviour φ') (x : S)
    (hl : ∀ y, O.rank y < O.rank x → φ y = φ' y) (hnow : φ x = φ' x) :
    (O.under φ).wideP m Vbar x = (O.under φ').wideP m Vbar x := by
  simp only [WideModel.wideP, WideModel.wideI]
  congr 1
  funext h
  rw [wideV_congr_now hO hζ hφ hφ' x hl hnow h]

/-- The count of powerlessness at a state agrees when the behaviours agree there and at every
lower-rank state. -/
theorem wideVL_congr_now (hO : O.Fits) (hζ : 0 < m.ζ)
    (hφ : IsBehaviour φ) (hφ' : IsBehaviour φ') (x : S)
    (hl : ∀ y, O.rank y < O.rank x → φ y = φ' y) (hnow : φ x = φ' x) :
    (O.under φ).wideVL m Vbar VLbar x = (O.under φ').wideVL m Vbar VLbar x := by
  have key : ∀ n, ∀ x : S, O.rank x = n → (∀ y, O.rank y < O.rank x → φ y = φ' y) →
      φ x = φ' x →
      (O.under φ).wideVL m Vbar VLbar x = (O.under φ').wideVL m Vbar VLbar x := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hxr hl hnow
      subst hxr
      by_cases hx : x ∈ O.terminal
      · rw [WideModel.wideVL_end (hO φ hφ) Vbar VLbar hx,
          WideModel.wideVL_end (hO φ' hφ') Vbar VLbar hx]
      · rw [WideModel.wideVL_move (hO φ hφ) Vbar VLbar hx,
          WideModel.wideVL_move (hO φ' hφ') Vbar VLbar hx]
        have hP : (O.under φ).wideP m Vbar x = (O.under φ').wideP m Vbar x :=
          wideP_congr_now hO hζ hφ hφ' x hl hnow
        have hlow : (O.under φ).wideLow m Vbar x = (O.under φ').wideLow m Vbar x := by
          simp only [WideModel.wideLow, hP]
        show ∑ b, (O.under φ).robot x b * (O.under φ).withStay m ((O.under φ).wideLow m Vbar x)
            ((O.under φ).wideVL m Vbar VLbar) b x =
          ∑ b, (O.under φ').robot x b * (O.under φ').withStay m ((O.under φ').wideLow m Vbar x)
            ((O.under φ').wideVL m Vbar VLbar) b x
        have hrob : (O.under φ).robot x = (O.under φ').robot x := hnow
        rw [hlow, hrob]
        refine Finset.sum_congr rfl fun b _ => congrArg (φ' x b * ·) ?_
        simp only [WideModel.withStay]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        dsimp only
        change (O.under φ').move b x y *
            (stayExp m.ωr (O.dur b x y) * (O.under φ').wideLow m Vbar x +
              expFactor m.ωr (O.dur b x y) * (O.under φ).wideVL m Vbar VLbar (O.next x y)) =
          (O.under φ').move b x y *
            (stayExp m.ωr (O.dur b x y) * (O.under φ').wideLow m Vbar x +
              expFactor m.ωr (O.dur b x y) * (O.under φ').wideVL m Vbar VLbar (O.next x y))
        by_cases hy : O.rank (O.next x y) < O.rank x
        · rw [ih (O.rank (O.next x y)) hy (O.next x y) rfl
            (fun z hz => hl z (hz.trans hy)) (hl _ hy)]
        · have hy' : O.rank x ≤ O.rank (O.next x y) := Nat.le_of_not_gt hy
          rw [(hO φ' hφ').move_rank b x hx y hy', zero_mul, zero_mul]
  exact key (O.rank x) x rfl hl hnow

/-- The Move value at a state is determined by the later choices and the present power of all. -/
theorem wideQMove_congr_now (hO : O.Fits) (hζ : 0 < m.ζ)
    (hφ : IsBehaviour φ) (hφ' : IsBehaviour φ') {x : S} (hx : x ∉ O.terminal)
    (hl : ∀ y, O.rank y < O.rank x → φ y = φ' y)
    (hP : (O.under φ).wideP m Vbar x = (O.under φ').wideP m Vbar x) (b : Ar) :
    (O.under φ).wideQMove m Vbar VLbar x b =
      (O.under φ').wideQMove m Vbar VLbar x b := by
  simp only [WideModel.wideQMove]
  apply congrArg (levelL m.η)
  simp only [WideModel.withStay]
  have hlow : (O.under φ).wideLow m Vbar x = (O.under φ').wideLow m Vbar x := by
    simp only [WideModel.wideLow, hP]
  rw [hlow]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  change (O.under φ').move b x y *
      (stayExp m.ωr (O.dur b x y) * (O.under φ').wideLow m Vbar x +
        expFactor m.ωr (O.dur b x y) * (O.under φ).wideVL m Vbar VLbar (O.next x y)) =
    (O.under φ').move b x y *
      (stayExp m.ωr (O.dur b x y) * (O.under φ').wideLow m Vbar x +
        expFactor m.ωr (O.dur b x y) * (O.under φ').wideVL m Vbar VLbar (O.next x y))
  by_cases hy : O.rank (O.next x y) < O.rank x
  · have hlower : ∀ z, O.rank z < O.rank (O.next x y) → φ z = φ' z :=
      fun z hz => hl z (hz.trans hy)
    rw [wideVL_congr_now hO hζ hφ hφ' (O.next x y) hlower (hl _ hy)]
  · have hy' : O.rank x ≤ O.rank (O.next x y) := Nat.le_of_not_gt hy
    rw [(hO φ' hφ').move_rank b x hx y hy', zero_mul, zero_mul]

omit [Fintype H] in
/-- The counts at a state agree when the behaviours agree at every lower-rank state where the
model goes on and at `x` itself, if the model goes on there; choices where the model ends do not
matter. -/
theorem wideV_congr_later (hO : O.Fits) (hζ : 0 < m.ζ)
    (hφ : IsBehaviour φ) (hφ' : IsBehaviour φ') (x : S)
    (hl : ∀ y, y ∉ O.terminal → O.rank y < O.rank x → φ y = φ' y)
    (hnow : x ∉ O.terminal → φ x = φ' x) (h : H) :
    (O.under φ).wideV m Vbar h x = (O.under φ').wideV m Vbar h x := by
  have key : ∀ n, ∀ x : S, O.rank x = n →
      (∀ y, y ∉ O.terminal → O.rank y < O.rank x → φ y = φ' y) →
      (x ∉ O.terminal → φ x = φ' x) → ∀ h,
      (O.under φ).wideV m Vbar h x = (O.under φ').wideV m Vbar h x := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hxr hl hnow h
      subst hxr
      by_cases hx : x ∈ O.terminal
      · rw [WideModel.wideV_end (hO φ hφ) hζ Vbar h hx,
          WideModel.wideV_end (hO φ' hφ') hζ Vbar h hx]
      · rw [WideModel.wideV_move (hO φ hφ) hζ Vbar h hx,
          WideModel.wideV_move (hO φ' hφ') hζ Vbar h hx]
        congr 1
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        dsimp only
        rw [countDens_congr_now m (hnow hx) h y]
        change (O.under φ').countDens m h x y * (O.under φ).wideV m Vbar h (O.next x y) =
          (O.under φ').countDens m h x y * (O.under φ').wideV m Vbar h (O.next x y)
        by_cases hterm : O.next x y ∈ O.terminal
        · rw [WideModel.wideV_end (hO φ hφ) hζ Vbar h hterm,
            WideModel.wideV_end (hO φ' hφ') hζ Vbar h hterm]
        · by_cases hy : O.rank (O.next x y) < O.rank x
          · rw [ih (O.rank (O.next x y)) hy (O.next x y) rfl
              (fun z hz hzy => hl z hz (hzy.trans hy)) (fun _ => hl _ hterm hy) h]
          · have hy' : O.rank x ≤ O.rank (O.next x y) := Nat.le_of_not_gt hy
            rw [WideModel.countDens_eq_zero (hO φ' hφ') hζ h hx hy', zero_mul, zero_mul]
  exact key (O.rank x) x rfl hl hnow h

/-- The power of all at a state agrees when the behaviours agree at every lower-rank state where
the model goes on and at `x` itself; choices where the model ends do not matter. -/
theorem wideP_congr_later (hO : O.Fits) (hζ : 0 < m.ζ)
    (hφ : IsBehaviour φ) (hφ' : IsBehaviour φ') (x : S)
    (hl : ∀ y, y ∉ O.terminal → O.rank y < O.rank x → φ y = φ' y)
    (hnow : x ∉ O.terminal → φ x = φ' x) :
    (O.under φ).wideP m Vbar x = (O.under φ').wideP m Vbar x := by
  simp only [WideModel.wideP, WideModel.wideI]
  congr 1
  funext h
  rw [wideV_congr_later hO hζ hφ hφ' x hl hnow h]

/-- The count of powerlessness at a state agrees when the behaviours agree at every lower-rank
state where the model goes on and at `x` itself; choices where the model ends do not matter. -/
theorem wideVL_congr_later (hO : O.Fits) (hζ : 0 < m.ζ)
    (hφ : IsBehaviour φ) (hφ' : IsBehaviour φ') (x : S)
    (hl : ∀ y, y ∉ O.terminal → O.rank y < O.rank x → φ y = φ' y)
    (hnow : x ∉ O.terminal → φ x = φ' x) :
    (O.under φ).wideVL m Vbar VLbar x = (O.under φ').wideVL m Vbar VLbar x := by
  have key : ∀ n, ∀ x : S, O.rank x = n →
      (∀ y, y ∉ O.terminal → O.rank y < O.rank x → φ y = φ' y) →
      (x ∉ O.terminal → φ x = φ' x) →
      (O.under φ).wideVL m Vbar VLbar x = (O.under φ').wideVL m Vbar VLbar x := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hxr hl hnow
      subst hxr
      by_cases hx : x ∈ O.terminal
      · rw [WideModel.wideVL_end (hO φ hφ) Vbar VLbar hx,
          WideModel.wideVL_end (hO φ' hφ') Vbar VLbar hx]
      · rw [WideModel.wideVL_move (hO φ hφ) Vbar VLbar hx,
          WideModel.wideVL_move (hO φ' hφ') Vbar VLbar hx]
        have hP : (O.under φ).wideP m Vbar x = (O.under φ').wideP m Vbar x :=
          wideP_congr_later hO hζ hφ hφ' x hl hnow
        have hlow : (O.under φ).wideLow m Vbar x = (O.under φ').wideLow m Vbar x := by
          simp only [WideModel.wideLow, hP]
        show ∑ b, (O.under φ).robot x b * (O.under φ).withStay m ((O.under φ).wideLow m Vbar x)
            ((O.under φ).wideVL m Vbar VLbar) b x =
          ∑ b, (O.under φ').robot x b * (O.under φ').withStay m ((O.under φ').wideLow m Vbar x)
            ((O.under φ').wideVL m Vbar VLbar) b x
        have hrob : (O.under φ).robot x = (O.under φ').robot x := hnow hx
        rw [hlow, hrob]
        refine Finset.sum_congr rfl fun b _ => congrArg (φ' x b * ·) ?_
        simp only [WideModel.withStay]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        dsimp only
        change (O.under φ').move b x y *
            (stayExp m.ωr (O.dur b x y) * (O.under φ').wideLow m Vbar x +
              expFactor m.ωr (O.dur b x y) * (O.under φ).wideVL m Vbar VLbar (O.next x y)) =
          (O.under φ').move b x y *
            (stayExp m.ωr (O.dur b x y) * (O.under φ').wideLow m Vbar x +
              expFactor m.ωr (O.dur b x y) * (O.under φ').wideVL m Vbar VLbar (O.next x y))
        by_cases hterm : O.next x y ∈ O.terminal
        · rw [WideModel.wideVL_end (hO φ hφ) Vbar VLbar hterm,
            WideModel.wideVL_end (hO φ' hφ') Vbar VLbar hterm]
        · by_cases hy : O.rank (O.next x y) < O.rank x
          · rw [ih (O.rank (O.next x y)) hy (O.next x y) rfl
              (fun z hz hzy => hl z hz (hzy.trans hy)) (fun _ => hl _ hterm hy)]
          · have hy' : O.rank x ≤ O.rank (O.next x y) := Nat.le_of_not_gt hy
            rw [(hO φ' hφ').move_rank b x hx y hy', zero_mul, zero_mul]
  exact key (O.rank x) x rfl hl hnow

/-- The Move value of an action at a state is determined by the choices at the lower-rank states
where the model goes on and by the present power of all; choices where the model ends do not
matter. -/
theorem wideQMove_congr_later (hO : O.Fits) (hζ : 0 < m.ζ)
    (hφ : IsBehaviour φ) (hφ' : IsBehaviour φ') {x : S} (hx : x ∉ O.terminal)
    (hl : ∀ y, y ∉ O.terminal → O.rank y < O.rank x → φ y = φ' y)
    (hP : (O.under φ).wideP m Vbar x = (O.under φ').wideP m Vbar x) (b : Ar) :
    (O.under φ).wideQMove m Vbar VLbar x b =
      (O.under φ').wideQMove m Vbar VLbar x b := by
  simp only [WideModel.wideQMove]
  apply congrArg (levelL m.η)
  simp only [WideModel.withStay]
  have hlow : (O.under φ).wideLow m Vbar x = (O.under φ').wideLow m Vbar x := by
    simp only [WideModel.wideLow, hP]
  rw [hlow]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  change O.move b x y *
      (stayExp m.ωr (O.dur b x y) * (O.under φ').wideLow m Vbar x +
        expFactor m.ωr (O.dur b x y) * (O.under φ).wideVL m Vbar VLbar (O.next x y)) =
    O.move b x y *
      (stayExp m.ωr (O.dur b x y) * (O.under φ').wideLow m Vbar x +
        expFactor m.ωr (O.dur b x y) * (O.under φ').wideVL m Vbar VLbar (O.next x y))
  by_cases hterm : O.next x y ∈ O.terminal
  · rw [WideModel.wideVL_end (hO φ hφ) Vbar VLbar hterm,
      WideModel.wideVL_end (hO φ' hφ') Vbar VLbar hterm]
  · by_cases hy : O.rank (O.next x y) < O.rank x
    · rw [wideVL_congr_later hO hζ hφ hφ' (O.next x y)
        (fun z hz hzy => hl z hz (hzy.trans hy)) (fun _ => hl _ hterm hy)]
    · have hy' : O.rank x ≤ O.rank (O.next x y) := Nat.le_of_not_gt hy
      have hmove : O.move b x y = 0 := (hO φ' hφ').move_rank b x hx y hy'
      rw [hmove, zero_mul, zero_mul]

end WideOpen

end SafeAgents

import Trial.Power.CompoundRefine

/-!
# Trial: the passage sums of a refined stretch against the coarse term

For `Trial/Power/CompoundVerdicts.lean`. A coarse waypoint `y` contributes `term(μ(y), q(y))`
times the value after it. When its stretch is refined, its place is taken by the itineraries through
the new model that realise it; their contribution is the passage sum with the weights `exitShare`.

* `passage_of_proportional`: under `Consistent` and `Proportional` the passage sum is the coarse
  term, for every multiplicative term that splits.
* `termReal_le_sum`: for `ζ ≥ 1`, volumes that add up to at most `W` and capabilities that add up
  to at least `Q` have terms `w^(1−ζ) q^ζ` that add up to at least that of `W` and `Q` (Jensen).
* `le_passage_of_subConsistent`: under `SubConsistent`, for `ζ ≥ 1`, the passage sum is at least
  the coarse term.

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

/-- an expectation of a finite sum with coefficients.

* `K`, `α`, `ι`: the scalars, the points and the indices (implicit)
* `[Field K]`: the scalars form a field
* `d`: the measure
* `t`: a finite set of indices
* `f`: a family of functions
* `v`: the coefficients

The result is `expect d (∑ i ∈ t, f i · * v i) = ∑ i ∈ t, expect d (f i) * v i`. -/
theorem compound_expect_sum_mul {K α ι : Type} [Field K] (d : Meas K α) (t : Finset ι)
    (f : ι → α → K) (v : ι → K) :
    Meas.expect d (fun a => ∑ i ∈ t, f i a * v i) = ∑ i ∈ t, Meas.expect d (f i) * v i := by
  simp only [Meas.expect, Finsupp.sum, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => (mul_assoc _ _ _).symm

namespace WayModel

variable {K D H A Ar X : Type}

/-- the passage sum depends on the weights of the terminal states only.

* `K`, `D`, `H`, `A`, `Ar`, `X`: as in `WayModel` (implicit)
* `[Field K]`: the scalars form a field
* `M`: the model
* `term`, `p₀`, `disc`: as in `WayModel.wayTerm`
* `g`, `g'`: two weights of the ends (implicit)
* `hg`: `g` and `g'` agree at the terminal states
* `h`: the human

The result is `M.passage … g h = M.passage … g' h`. -/
theorem passage_congr [Field K] (M : WayModel K D H A Ar X) (term : K → K → K) (p₀ : K)
    (disc : D → K) {g g' : X → K} (hg : ∀ e, M.terminal e = true → g e = g' e) (h : H) :
    M.passage term p₀ disc g h = M.passage term p₀ disc g' h := by
  have e : M.endVal g 0 = M.endVal g' 0 := funext fun x => by
    unfold endVal
    split_ifs with hx
    · exact hg x hx
    · rfl
  unfold passage
  rw [e]

section Order

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] {M : WayModel K D H A Ar X}

/-- the passage sum is monotone in the weights of the terminal states, for sound data.

* `K`, `D`, `H`, `A`, `Ar`, `X`: as in `WayModel` (implicit)
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `M`: the model (implicit)
* `hM`: the rank law of `M`
* `hs`: the data of `M` are sound
* `term`: the term (implicit)
* `ht`: `term` is not negative on arguments that are not negative
* `p₀`: the yardstick (implicit)
* `hp`: `p₀` is not negative
* `disc`: the discount (implicit)
* `hd`: `disc` is not negative
* `g`, `g'`: two weights of the ends (implicit)
* `hg`: `g ≤ g'` at the terminal states
* `h`: the human
* `x`: the state

The result is `M.passage … g h x ≤ M.passage … g' h x`. -/
theorem passage_mono (hM : M.RankLaw) (hs : M.Sound) {term : K → K → K}
    (ht : ∀ w q, 0 ≤ w → 0 ≤ q → 0 ≤ term w q) {p₀ : K} (hp : 0 ≤ p₀) {disc : D → K}
    (hd : ∀ d, 0 ≤ disc d) {g g' : X → K} (hg : ∀ e, M.terminal e = true → g e ≤ g' e) (h : H)
    (x : X) : M.passage term p₀ disc g h x ≤ M.passage term p₀ disc g' h x := by
  unfold passage
  rw [solve_eq_sum_goals hM, solve_eq_sum_goals hM]
  refine Finset.sum_le_sum fun γ _ =>
    mul_le_mul_of_nonneg_left ?_ (goalTerm_nonneg hs ht hp hd h γ x)
  unfold endVal
  split_ifs with hx
  · exact hg _ hx
  · exact le_rfl

/-- the volume `Ψ_h(y)` of a waypoint is positive, for sound data.

* `K`, `D`, `H`, `A`, `Ar`, `X`: as in `WayModel` (implicit)
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `M`: the model (implicit)
* `hs`: the data of `M` are sound
* `h`: the human
* `y`: the waypoint

The result is `0 < M.wayW h y`. -/
theorem wayW_pos (hs : M.Sound) (h : H) (y : Option A × X) : 0 < M.wayW h y := by
  refine mul_pos ?_ (hs.stateW_pos y.2)
  cases y.1 with
  | none => exact zero_lt_one
  | some a => exact hs.actW_pos h a

/-- the volume of a goal is positive, for sound data and a positive yardstick.

* `K`, `D`, `H`, `A`, `Ar`, `X`: as in `WayModel` (implicit)
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `M`: the model (implicit)
* `hs`: the data of `M` are sound
* `p₀`: the yardstick (implicit)
* `hp`: `p₀` is positive
* `h`: the human
* `g`: the goal

The result is `0 < M.goalVol p₀ h g`. -/
theorem goalVol_pos (hs : M.Sound) {p₀ : K} (hp : 0 < p₀) (h : H) (g : List (Option A × X)) :
    0 < M.goalVol p₀ h g := by
  induction g with
  | nil => exact zero_lt_one
  | cons y g ih => exact mul_pos (div_pos (wayW_pos hs h y) hp) ih

/-- **The mean of a passage sum as one sum** over the entry states and the goals from them, for a
multiplicative term: each goal with the term of its volume and its capability, weighted by the
probability of the entry and by the weight of its end.

* `K`, `D`, `H`, `A`, `Ar`, `X`: as in `WayModel` (implicit)
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `M`: the model (implicit)
* `hM`: the rank law of `M`
* `hs`: the data of `M` are sound
* `term`: the term (implicit)
* `ht`: `term` is multiplicative
* `p₀`: the yardstick (implicit)
* `hp`: `p₀` is not negative
* `disc`: the discount (implicit)
* `hd`: `disc` is not negative
* `g`: the weights of the ends
* `h`: the human
* `μ`: the entry law

The result is that equation. -/
theorem expect_passage (hM : M.RankLaw) (hs : M.Sound) {term : K → K → K} (ht : TermMul term)
    {p₀ : K} (hp : 0 ≤ p₀) {disc : D → K} (hd : ∀ d, 0 ≤ disc d) (g : X → K) (h : H)
    (μ : Meas K X) :
    Meas.expect μ (M.passage term p₀ disc g h) =
      ∑ i ∈ μ.support.sigma (M.goals h), μ i.1 * M.endVal g 0 (goalEnd i.1 i.2) *
        term (M.goalVol p₀ h i.2) (M.goalCap disc h i.1 i.2) := by
  rw [Finset.sum_sigma]
  refine Finset.sum_congr rfl fun z _ => ?_
  change μ z * linSolve M.rank (M.endVal g 0) (M.countKern term p₀ disc h) z = _
  rw [solve_eq_sum_goals hM, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [(goalTerm_eq hs ht hp hd h γ z).1]
  ring

end Order

end WayModel

section Stretch

variable {K D H A Ar X Z : Type}

/-- **The itineraries that realise a coarse waypoint contribute what it contributed**, under
`Consistent` and `Proportional`, for a multiplicative term that splits.

* `K`, `D`, `H`, `A`, `Ar`: as in `WayModel` (implicit)
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `X`, `Z`: the states of the parent and of the child (implicit)
* `M`: the parent model (implicit)
* `hM`: the data of `M` are sound
* `C`: the child model (implicit)
* `hC`: the rank law of `C`
* `hs`: the data of `C` are sound
* `term`: the term (implicit)
* `ht`: `term` is multiplicative
* `hsp`: `term` splits
* `p₀`: the yardstick (implicit)
* `hp`: `p₀` is positive
* `disc`: the discount (implicit)
* `hd`: `disc` is not negative
* `x`, `μ`, `ε`, `act`: the stretch, as in `Consistent` (implicit)
* `hc`, `hpr`: the refinement is consistent and proportional
* `h`: the human
* `y`: the coarse waypoint (implicit)
* `hy`: `y` is one of the move that is refined

The result is the equation of the mean passage sum with the coarse term. -/
theorem passage_of_proportional [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {M : WayModel K D H A Ar X} {C : WayModel K D H A Ar Z} (hM : M.Sound) (hC : C.RankLaw)
    (hs : C.Sound) {term : K → K → K} (ht : TermMul term) (hsp : TermSplits term) {p₀ : K}
    (hp : 0 < p₀) {disc : D → K} (hd : ∀ d, 0 ≤ disc d) {x : X} {μ : Meas K Z}
    {ε : Z → Meas K X} {act : H → Z → Option A} (hc : Consistent M C p₀ disc x μ ε act)
    (hpr : Proportional M C p₀ disc x μ ε act) (h : H) {y : Option A × X}
    (hy : y ∈ M.ways h x) :
    Meas.expect μ (C.passage term p₀ disc (exitShare ε (act h) y) h) =
      M.wayTerm term p₀ disc h x y := by
  have hW : 0 < M.wayW h y / p₀ := div_pos (WayModel.wayW_pos hM h y) hp
  have hQ : 0 ≤ M.aimQ disc h x y := Meas.expect_nonneg (hM.aim_sub h x y).1 fun d _ => hd d
  have hv := hc.volume h y hy
  rw [WayModel.expect_passage hC hs (term := fun w _ => w)
    ⟨rfl, fun _ _ _ _ _ _ _ _ => rfl⟩ hp.le hd] at hv
  rw [WayModel.expect_passage hC hs ht hp.le hd, WayModel.wayTerm]
  have key : ∀ i ∈ μ.support.sigma (C.goals h),
      μ i.1 * C.endVal (exitShare ε (act h) y) 0 (WayModel.goalEnd i.1 i.2) *
        term (C.goalVol p₀ h i.2) (C.goalCap disc h i.1 i.2) =
      μ i.1 * C.endVal (exitShare ε (act h) y) 0 (WayModel.goalEnd i.1 i.2) *
        C.goalVol p₀ h i.2 * (term (M.wayW h y / p₀) (M.aimQ disc h x y) / (M.wayW h y / p₀)) := by
    rintro ⟨z, g⟩ hi
    obtain ⟨hz, hg⟩ := Finset.mem_sigma.1 hi
    by_cases hT : C.terminal (WayModel.goalEnd z g) = true
    · by_cases he : exitShare ε (act h) y (WayModel.goalEnd z g) = 0
      · simp [WayModel.endVal, hT, he]
      · have e := hpr h y hy z hz g ((WayModel.mem_goals hC h g z).1 hg) hT he
        have hr : 0 ≤ C.goalVol p₀ h g / (M.wayW h y / p₀) :=
          div_nonneg (WayModel.goalVol_pos hs hp h g).le hW.le
        have e1 : (M.wayW h y / p₀) * (C.goalVol p₀ h g / (M.wayW h y / p₀)) =
            C.goalVol p₀ h g := mul_div_cancel₀ _ hW.ne'
        have e2 : M.aimQ disc h x y * (C.goalVol p₀ h g / (M.wayW h y / p₀)) =
            C.goalCap disc h z g := by
          rw [← mul_div_assoc, mul_comm (M.aimQ disc h x y), ← e, mul_div_cancel_right₀ _ hW.ne']
        have e3 := hsp _ _ _ hW.le hQ hr
        rw [e1, e2] at e3
        rw [e3]
        ring
    · simp [WayModel.endVal, hT]
  rw [Finset.sum_congr rfl key, ← Finset.sum_mul, ← hv]
  exact mul_div_cancel₀ _ hW.ne'

/-- **The terms of the parts add up to at least the term of the whole** (`ζ ≥ 1`): when the volumes
of the parts add up to at most the volume `W` and their capabilities to at least the capability `Q`.

* `ι`: the parts (implicit)
* `s`: the finite set of the parts
* `ζ`: the exponent (implicit)
* `hζ`: `ζ` is at least 1
* `r`: the weights of the parts
* `hr`: the weights are not negative
* `w`: the volumes of the parts
* `hw`: the volumes are positive
* `q`: the capabilities of the parts
* `hq`: the capabilities are not negative
* `W`, `Q`: the volume and the capability of the whole (implicit)
* `hWs`: the volumes add up to at most `W`
* `hQ`: `Q` is not negative
* `hQs`: the capabilities add up to at least `Q`

The result is `termReal ζ W Q ≤ ∑ i ∈ s, r i * termReal ζ (w i) (q i)`. -/
theorem termReal_le_sum {ι : Type} (s : Finset ι) {ζ : ℝ} (hζ : 1 ≤ ζ) (r w q : ι → ℝ)
    (hr : ∀ i ∈ s, 0 ≤ r i) (hw : ∀ i ∈ s, 0 < w i) (hq : ∀ i ∈ s, 0 ≤ q i) {W Q : ℝ}
    (hWs : ∑ i ∈ s, r i * w i ≤ W) (hQ : 0 ≤ Q) (hQs : Q ≤ ∑ i ∈ s, r i * q i) :
    termReal ζ W Q ≤ ∑ i ∈ s, r i * termReal ζ (w i) (q i) := by
  have hrw : ∀ i ∈ s, 0 ≤ r i * w i := fun i hi => mul_nonneg (hr i hi) (hw i hi).le
  rcases (Finset.sum_nonneg hrw).eq_or_lt with h0 | hS
  · have hri : ∀ i ∈ s, r i = 0 := fun i hi =>
      (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg hrw).1 h0.symm i hi)).resolve_right
        (hw i hi).ne'
    have hQ0 : Q = 0 := le_antisymm (hQs.trans (le_of_eq
      (Finset.sum_eq_zero fun i hi => by rw [hri i hi, zero_mul]))) hQ
    rw [hQ0, Finset.sum_eq_zero fun i hi => by rw [hri i hi, zero_mul], termReal,
      Real.zero_rpow (by linarith), mul_zero]
  · set S := ∑ i ∈ s, r i * w i with hSd
    have hJ := Real.rpow_arith_mean_le_arith_mean_rpow s (fun i => r i * w i / S)
      (fun i => q i / w i) (fun i hi => div_nonneg (hrw i hi) hS.le)
      (by rw [← Finset.sum_div, ← hSd, div_self hS.ne'])
      (fun i hi => div_nonneg (hq i hi) (hw i hi).le) hζ
    have e1 : ∑ i ∈ s, r i * w i / S * (q i / w i) = (∑ i ∈ s, r i * q i) / S := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i hi => ?_
      have := (hw i hi).ne'
      field_simp
    have e2 : ∀ i ∈ s, S * (r i * w i / S * (q i / w i) ^ ζ) = r i * termReal ζ (w i) (q i) :=
      fun i hi => by
        have hwi := hw i hi
        have hwz := (Real.rpow_pos_of_pos hwi ζ).ne'
        rw [Real.div_rpow (hq i hi) hwi.le, termReal, Real.rpow_sub hwi, Real.rpow_one]
        field_simp
    have h1 : W ^ (1 - ζ) ≤ S ^ (1 - ζ) :=
      Real.rpow_le_rpow_of_nonpos hS hWs (by linarith)
    have h2 : Q ^ ζ ≤ (∑ i ∈ s, r i * q i) ^ ζ := Real.rpow_le_rpow hQ hQs (by linarith)
    have hq0 : 0 ≤ ∑ i ∈ s, r i * q i :=
      Finset.sum_nonneg fun i hi => mul_nonneg (hr i hi) (hq i hi)
    have e3 : S ^ (1 - ζ) * (∑ i ∈ s, r i * q i) ^ ζ =
        S * ((∑ i ∈ s, r i * q i) / S) ^ ζ := by
      have hSz := (Real.rpow_pos_of_pos hS ζ).ne'
      rw [Real.div_rpow hq0 hS.le, Real.rpow_sub hS, Real.rpow_one]
      field_simp
    calc termReal ζ W Q ≤ S ^ (1 - ζ) * (∑ i ∈ s, r i * q i) ^ ζ :=
          mul_le_mul h1 h2 (Real.rpow_nonneg hQ ζ) (Real.rpow_nonneg hS.le _)
      _ = S * (∑ i ∈ s, r i * w i / S * (q i / w i)) ^ ζ := by rw [e3, e1]
      _ ≤ S * ∑ i ∈ s, r i * w i / S * (q i / w i) ^ ζ := mul_le_mul_of_nonneg_left hJ hS.le
      _ = ∑ i ∈ s, r i * termReal ζ (w i) (q i) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl e2

/-- **The itineraries that realise a coarse waypoint contribute at least what it contributed**,
under `SubConsistent`, for the note's term with `ζ ≥ 1`.

* `D`, `H`, `A`, `Ar`: as in `WayModel` (implicit)
* `X`, `Z`: the states of the parent and of the child (implicit)
* `M`: the parent model (implicit)
* `hM`: the data of `M` are sound
* `C`: the child model (implicit)
* `hC`: the rank law of `C`
* `hs`: the data of `C` are sound
* `ζ`: the exponent (implicit)
* `hζ`: `ζ` is at least 1
* `p₀`: the yardstick (implicit)
* `hp`: `p₀` is positive
* `disc`: the discount (implicit)
* `hd`: `disc` is not negative
* `x`, `μ`, `ε`, `act`: the stretch, as in `Consistent` (implicit)
* `hμ`: the entry law has no negative weight
* `hε`: the exit law has no negative weight at an exit
* `hc`: the refinement is at least consistent
* `h`: the human
* `y`: the coarse waypoint (implicit)
* `hy`: `y` is one of the move that is refined

The result is `M.wayTerm (termReal ζ) p₀ disc h x y ≤ …`, the mean passage sum. -/
theorem le_passage_of_subConsistent {M : WayModel ℝ D H A Ar X} {C : WayModel ℝ D H A Ar Z}
    (hM : M.Sound) (hC : C.RankLaw) (hs : C.Sound) {ζ : ℝ} (hζ : 1 ≤ ζ) {p₀ : ℝ} (hp : 0 < p₀)
    {disc : D → ℝ} (hd : ∀ d, 0 ≤ disc d) {x : X} {μ : Meas ℝ Z} (hμ : Meas.NonNeg μ)
    {ε : Z → Meas ℝ X} (hε : ∀ e, C.terminal e = true → Meas.NonNeg (ε e))
    {act : H → Z → Option A} (hc : SubConsistent M C p₀ disc x μ ε act) (h : H)
    {y : Option A × X} (hy : y ∈ M.ways h x) :
    M.wayTerm (termReal ζ) p₀ disc h x y ≤
      Meas.expect μ (C.passage (termReal ζ) p₀ disc (exitShare ε (act h) y) h) := by
  have hQ : 0 ≤ M.aimQ disc h x y := Meas.expect_nonneg (hM.aim_sub h x y).1 fun d _ => hd d
  have hr : ∀ i ∈ μ.support.sigma (C.goals h),
      0 ≤ μ i.1 * C.endVal (exitShare ε (act h) y) 0 (WayModel.goalEnd i.1 i.2) := fun i _ => by
    refine mul_nonneg ((Meas.nonNeg_iff _).1 hμ i.1) ?_
    unfold WayModel.endVal
    split_ifs with hT
    · unfold exitShare
      split_ifs
      · exact (Meas.nonNeg_iff _).1 (hε _ hT) y.2
      · exact le_rfl
    · exact le_rfl
  have hv : ∑ i ∈ μ.support.sigma (C.goals h),
      μ i.1 * C.endVal (exitShare ε (act h) y) 0 (WayModel.goalEnd i.1 i.2) *
        C.goalVol p₀ h i.2 ≤ M.wayW h y / p₀ :=
    (WayModel.expect_passage hC hs (term := fun w _ => w) ⟨rfl, fun _ _ _ _ _ _ _ _ => rfl⟩
      hp.le hd (exitShare ε (act h) y) h μ).symm.trans_le (hc.volume h y hy)
  have hq : M.aimQ disc h x y ≤ ∑ i ∈ μ.support.sigma (C.goals h),
      μ i.1 * C.endVal (exitShare ε (act h) y) 0 (WayModel.goalEnd i.1 i.2) *
        C.goalCap disc h i.1 i.2 :=
    (hc.capability h y hy).trans_eq (WayModel.expect_passage hC hs (term := fun _ q => q)
      ⟨rfl, fun _ _ _ _ _ _ _ _ => rfl⟩ hp.le hd (exitShare ε (act h) y) h μ)
  rw [WayModel.expect_passage hC hs (termReal_termMul ζ) hp.le hd, WayModel.wayTerm]
  exact termReal_le_sum _ hζ _ _ _ hr (fun i _ => WayModel.goalVol_pos hs hp h i.2)
    (fun i _ => (WayModel.goalTerm_eq hs (termReal_termMul ζ) hp.le hd h i.2 i.1).2.2) hv hQ hq

end Stretch

end SafeAgents

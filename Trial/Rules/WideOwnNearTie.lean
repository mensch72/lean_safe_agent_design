import Trial.Rules.WideOwnPick

/-!
# A near-tie can reverse the own-levels pick

This is a one-state, two-action model of the fixed-point and lexicographic-selection part of
`WideRule.PickedAt`. The coordinate of a probability law is its probability of `true`. The same
continuous fixed-point map is used on the continuum and on the grid; only the first picking level
changes, by at most `δ`. For arbitrarily small `δ`, the unique continuum pick and the unique grid
pick are different.

This module deliberately does not claim to instantiate the full `WideProposal` model on a
`SimpleFunc` grid. It isolates the selection obstruction: without a positive gap, a uniform error
bound on the levels alone does not bound the error of the pick.
-/

namespace SafeAgents

open MeasureTheory Constrained Set Filter WideOpen

namespace OwnGridCounter

noncomputable section

/-- Probability laws on two actions, as used by `WideRule.exists_fixed_pick`. -/
abbrev Choice := WideOpen.probs Bool

/-- The probability of the action `true`. -/
def coord (q : Choice) : ℝ := q.1 true

/-- The law that takes `true` with probability `p`. -/
def mk (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Choice :=
  ⟨fun b => if b then p else 1 - p, by
    constructor
    · intro b
      cases b <;> dsimp <;> linarith
    · rw [Fintype.sum_bool]
      dsimp
      ring⟩

/-- The lower of the two fixed points. -/
def low : Choice := mk (1 / 2) (by norm_num) (by norm_num)

/-- The higher of the two fixed points. -/
def high : Choice := mk (3 / 4) (by norm_num) (by norm_num)

theorem coord_nonneg (q : Choice) : 0 ≤ coord q := q.2.1 true

theorem coord_le_one (q : Choice) : coord q ≤ 1 := by
  have h := q.2.2
  rw [Fintype.sum_bool] at h
  have hfalse := q.2.1 false
  dsimp [coord]
  linarith

theorem coord_mk (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : coord (mk p hp0 hp1) = p := rfl

theorem coord_low : coord low = 1 / 2 := rfl

theorem coord_high : coord high = 3 / 4 := rfl

theorem coord_false (q : Choice) : q.1 false = 1 - coord q := by
  have h := q.2.2
  rw [Fintype.sum_bool] at h
  dsimp [coord]
  linarith

/-- A law on two actions is determined by its probability of `true`. -/
theorem choice_ext {q q' : Choice} (h : coord q = coord q') : q = q' := by
  apply Subtype.ext
  funext b
  cases b
  · rw [coord_false, coord_false, h]
  · exact h

/-- A continuous polynomial with exactly two fixed points in the unit interval. -/
def F (p : ℝ) : ℝ := -p ^ 3 + (7 / 4) * p ^ 2 + 3 / 16

theorem F_range {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ F p ∧ F p ≤ 1 := by
  have hsquare : 0 ≤ p ^ 2 := sq_nonneg p
  have hlower : 0 ≤ p ^ 2 * (7 / 4 - p) :=
    mul_nonneg hsquare (by linarith)
  have hprod : 0 ≤ p * (1 - p) := mul_nonneg hp0 (by linarith)
  have hupper : 0 ≤ (1 - p) * (4 * (p * (1 - p)) + (3 - p)) :=
    mul_nonneg (by linarith) (by nlinarith)
  constructor
  · dsimp [F]
    nlinarith
  · dsimp [F]
    nlinarith

/-- The fixed-point map on laws. -/
def map (q : Choice) : Bool → ℝ :=
  fun b => if b then F (coord q) else 1 - F (coord q)

theorem map_prob (q : Choice) : (∀ b, 0 ≤ map q b) ∧ ∑ b, map q b = 1 := by
  obtain ⟨h0, h1⟩ := F_range (coord_nonneg q) (coord_le_one q)
  constructor
  · intro b
    cases b <;> dsimp [map] <;> linarith
  · rw [Fintype.sum_bool]
    dsimp [map]
    ring

/-- The fixed-point map as an endomorphism of the probability simplex. -/
def mapChoice (q : Choice) : Choice := ⟨map q, map_prob q⟩

/-- The own-levels equation at this one state. -/
def Solution (q : Choice) : Prop := mapChoice q = q

theorem coord_mapChoice (q : Choice) : coord (mapChoice q) = F (coord q) := rfl

theorem continuous_coord : Continuous coord :=
  (continuous_apply true).comp continuous_subtype_val

theorem continuous_F : Continuous F := by
  unfold F
  fun_prop

theorem continuous_mapChoice : Continuous mapChoice := by
  refine Continuous.subtype_mk (continuous_pi fun b => ?_) (fun q => map_prob q)
  cases b
  · exact continuous_const.sub (continuous_F.comp continuous_coord)
  · exact continuous_F.comp continuous_coord

/-- The fixed points are exactly `low` and `high`. -/
theorem solution_iff (q : Choice) : Solution q ↔ q = low ∨ q = high := by
  constructor
  · intro h
    have hc := congrArg coord h
    rw [coord_mapChoice] at hc
    have hfactor : (coord q - 1 / 2) ^ 2 * (coord q - 3 / 4) = 0 := by
      dsimp [F] at hc
      nlinarith
    rcases mul_eq_zero.mp hfactor with hlow | hhigh
    · left
      apply choice_ext
      rw [coord_low]
      have hs : coord q - 1 / 2 = 0 := (sq_eq_zero_iff).1 hlow
      linarith
    · right
      apply choice_ext
      rw [coord_high]
      linarith
  · rintro (rfl | rfl)
    · apply choice_ext
      rw [coord_mapChoice, coord_low]
      norm_num [F]
    · apply choice_ext
      rw [coord_mapChoice, coord_high]
      norm_num [F]

theorem solution_low : Solution low := (solution_iff low).2 (Or.inl rfl)

theorem solution_high : Solution high := (solution_iff high).2 (Or.inr rfl)

/-- The first picking level. `δ = 0` is the continuum and `δ > 0` is the grid. -/
def level (ε δ : ℝ) (q : Choice) : ℝ := ε * coord q + δ * (1 - 2 * coord q)

/-- The second picking level is constant, so the first level decides this example. -/
def lost (_ : Choice) : ℝ := 0

/-- Lexicographic selection by long-term power and then by lack of control. -/
def Picked (ε δ : ℝ) (q : Choice) : Prop :=
  Solution q ∧ ∀ q', Solution q' → AtLeast [level ε δ, lost] q q'

theorem continuous_level (ε δ : ℝ) : Continuous (level ε δ) := by
  unfold level
  exact (continuous_const.mul continuous_coord).add
    (continuous_const.mul (continuous_const.sub (continuous_const.mul continuous_coord)))

theorem atLeast_levels {ε δ : ℝ} (q q' : Choice) :
    AtLeast [level ε δ, lost] q q' ↔ level ε δ q' ≤ level ε δ q := by
  simp [AtLeast, lost, le_iff_lt_or_eq, or_comm]

theorem level_low (ε δ : ℝ) : level ε δ low = ε / 2 := by
  norm_num [level, coord_low]
  ring

theorem level_high (ε δ : ℝ) : level ε δ high = 3 * ε / 4 - δ / 2 := by
  norm_num [level, coord_high]
  ring

/-- On the continuum (`δ = 0`), `high` is the unique pick. -/
theorem picked_continuum {ε : ℝ} (hε : 0 < ε) (q : Choice) :
    Picked ε 0 q ↔ q = high := by
  constructor
  · intro h
    rcases (solution_iff q).1 h.1 with rfl | rfl
    · have hle := (atLeast_levels low high).1 (h.2 high solution_high)
      rw [level_low, level_high] at hle
      norm_num at hle
      linarith
    · rfl
  · rintro rfl
    refine ⟨solution_high, fun q' hq' => (atLeast_levels high q').2 ?_⟩
    rcases (solution_iff q').1 hq' with rfl | rfl
    · rw [level_low, level_high]
      norm_num
      linarith
    · exact le_rfl

/-- If the grid perturbation exceeds half the continuum gap, `low` is the unique grid pick. -/
theorem picked_grid {ε δ : ℝ} (hε : 0 < ε) (hflip : ε < 2 * δ) (q : Choice) :
    Picked ε δ q ↔ q = low := by
  constructor
  · intro h
    rcases (solution_iff q).1 h.1 with rfl | rfl
    · rfl
    · have hle := (atLeast_levels high low).1 (h.2 low solution_low)
      rw [level_low, level_high] at hle
      linarith
  · rintro rfl
    refine ⟨solution_low, fun q' hq' => (atLeast_levels low q').2 ?_⟩
    rcases (solution_iff q').1 hq' with rfl | rfl
    · exact le_rfl
    · rw [level_low, level_high]
      linarith

/-- The grid changes the first picking level by at most `δ` everywhere on the simplex. -/
theorem level_error {δ : ℝ} (hδ : 0 ≤ δ) (ε : ℝ) (q : Choice) :
    |level ε δ q - level ε 0 q| ≤ δ := by
  have hp0 := coord_nonneg q
  have hp1 := coord_le_one q
  have habs : |1 - 2 * coord q| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have e : level ε δ q - level ε 0 q = δ * (1 - 2 * coord q) := by
    simp only [level]
    ring
  rw [e, abs_mul, abs_of_nonneg hδ]
  calc
    δ * |1 - 2 * coord q| ≤ δ * 1 := mul_le_mul_of_nonneg_left habs hδ
    _ = δ := mul_one δ

/-- The two picks stay a fixed distance apart. -/
theorem dist_picks : dist low high = 1 / 4 := by
  rw [Subtype.dist_eq]
  apply le_antisymm
  · rw [dist_pi_le_iff (by norm_num)]
    intro b
    cases b <;> norm_num [low, high, mk, Real.dist_eq]
  · calc (1 / 4 : ℝ) = |low.1 true - high.1 true| := by norm_num [low, high, mk]
      _ = dist (low.1 true) (high.1 true) := (Real.dist_eq _ _).symm
      _ ≤ dist (low : Bool → ℝ) (high : Bool → ℝ) := dist_le_pi_dist _ _ true

/-- **Arbitrarily accurate levels can give the other pick.**

For every `η > 0` there are positive `ε, δ < η` such that the continuum and grid levels differ by
at most `δ` everywhere, the continuum has the unique pick `high`, and the grid has the unique pick
`low`. Thus a bound on level error alone cannot give a corresponding bound on the picked law. -/
theorem exists_near_tie_pick_flip {η : ℝ} (hη : 0 < η) :
    ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧ δ < η ∧
      (∀ q, |level ε δ q - level ε 0 q| ≤ δ) ∧
      (∀ q, Picked ε 0 q ↔ q = high) ∧
      (∀ q, Picked ε δ q ↔ q = low) := by
  refine ⟨η / 2, η / 2, by positivity, by positivity, by linarith, ?_, ?_, ?_⟩
  · exact fun q => level_error (by positivity) (η / 2) q
  · exact fun q => picked_continuum (by positivity) q
  · exact fun q => picked_grid (by positivity) (by linarith) q

end

end OwnGridCounter

end SafeAgents

import Trial.Rules.RoughSoftStructural

/-!
# The least fixed-horizon soft missing-waypoint bound as an infimum

The valid numerical bounds at a fixed horizon form a nonempty, lower-bounded,
upward-closed subset of `ℝ`.  Consequently its infimum is valid and is the least
bound.  This gives an unconditional existence theorem and reduces every lower
bound to a statement about all valid numerical bounds, without constructing an
extremal hierarchy.  We also settle the previously uncovered edge `δ = 0` for
arbitrary softness and classify when the older horizon-two `powerRec` candidate
is least.

What remains open here is the exact scalar value for `n = 2`, `β > 0` and
`δ > 0`: we prove only the sandwich `2ε ≤ inf ≤ 2ε + 2βε`, with
`ε = bitsLost δ / ζ`, and no stronger lower bound or attaining hierarchy.
-/

namespace SafeAgents.Rough.SoftMissingInfimum

open Hierarchy Constrained OpenHier Finset
open SafeAgents.Rough.RecurrenceGap
open SafeAgents.Rough.SoftStructural
open SafeAgents.Rough.MissingSoft
open SafeAgents.Rough.TightRecurrence

variable {m : MetricPar} {δ : ℝ}

/-- The infimum of all numerical bounds valid at one fixed horizon. -/
noncomputable def softMissingBoundInf (m : MetricPar) (δ : ℝ) (n : ℕ) : ℝ :=
  sInf {B : ℝ | SoftMissingBoundAt m δ n B}

/-- A larger numerical bound remains valid. -/
theorem softMissingBoundAt_mono_bound {n : ℕ} {B C : ℝ} (hBC : B ≤ C)
    (h : SoftMissingBoundAt m δ n B) : SoftMissingBoundAt m δ n C := by
  intro H A Ar ι St _ _ N N' p p' hm hN hN' hS hS' hc hc' hw s hs j
  exact (h H A Ar ι St N N' p p' hm hN hN' hS hS' hc hc' hw s hs j).trans hBC

/-- The one-sided recurrence makes the set of valid bounds nonempty. -/
theorem softMissingBounds_nonempty (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η)
    (hβ : 0 ≤ m.β) (h0 : 0 ≤ δ) (h1 : δ < 1) (n : ℕ) :
    {B : ℝ | SoftMissingBoundAt m δ n B}.Nonempty := by
  refine ⟨wayPower m (bitsLost δ / m.ζ) 0 n, ?_⟩
  exact softMissingBoundAt_wayPower hζ hξ hη δ hβ h0 h1 n

/-- The one-action corridors bound every valid numerical bound from below. -/
theorem softMissingBounds_bddBelow (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (h0 : 0 ≤ δ) (h1 : δ < 1) (n : ℕ) :
    BddBelow {B : ℝ | SoftMissingBoundAt m δ n B} := by
  refine ⟨n * (bitsLost δ / m.ζ), ?_⟩
  intro B hB
  exact softMissingBoundAt_linear_lower hζ hξ hη hp₀ hω h0 h1 hB

/-- The infimum of all valid fixed-horizon bounds is itself valid. -/
theorem softMissingBoundAt_inf (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η)
    (hβ : 0 ≤ m.β) (h0 : 0 ≤ δ) (h1 : δ < 1) (n : ℕ) :
    SoftMissingBoundAt m δ n (softMissingBoundInf m δ n) := by
  have hne := softMissingBounds_nonempty hζ hξ hη hβ h0 h1 n
  intro H A Ar ι St _ _ N N' p p' hm hN hN' hS hS' hc hc' hw s hs j
  unfold softMissingBoundInf
  apply le_csInf hne
  intro B hB
  change SoftMissingBoundAt m δ n B at hB
  exact hB H A Ar ι St N N' p p' hm hN hN' hS hS' hc hc' hw s hs j

/-- Every fixed horizon has an exact least numerical bound, namely the infimum
of its valid bounds.  No explicit extremal hierarchy is needed for existence. -/
theorem leastSoftMissingBoundAt_inf (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (hβ : 0 ≤ m.β) (h0 : 0 ≤ δ) (h1 : δ < 1)
    (n : ℕ) : LeastSoftMissingBoundAt m δ n (softMissingBoundInf m δ n) := by
  refine ⟨softMissingBoundAt_inf hζ hξ hη hβ h0 h1 n, ?_⟩
  intro C hC
  unfold softMissingBoundInf
  exact csInf_le (softMissingBounds_bddBelow hζ hξ hη hp₀ hω h0 h1 n) hC

/-- Once the infimum is known, validity is exactly the upper-ray condition. -/
theorem softMissingBounds_eq_Ici (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (hβ : 0 ≤ m.β) (h0 : 0 ≤ δ) (h1 : δ < 1)
    (n : ℕ) :
    {B : ℝ | SoftMissingBoundAt m δ n B} = Set.Ici (softMissingBoundInf m δ n) := by
  ext B
  simp only [Set.mem_ofPred_eq, Set.mem_Ici]
  constructor
  · intro hB
    unfold softMissingBoundInf
    exact csInf_le (softMissingBounds_bddBelow hζ hξ hη hp₀ hω h0 h1 n) hB
  · intro hB
    exact softMissingBoundAt_mono_bound hB (softMissingBoundAt_inf hζ hξ hη hβ h0 h1 n)

/-- A scalar is a lower bound for the exact least value precisely when it lower
bounds every valid numerical bound.  This is the remaining obligation for any
explicit horizon-two lower-bound construction. -/
theorem le_softMissingBoundInf_iff (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (hβ : 0 ≤ m.β) (h0 : 0 ≤ δ) (h1 : δ < 1)
    (n : ℕ) {L : ℝ} :
    L ≤ softMissingBoundInf m δ n ↔ ∀ C, SoftMissingBoundAt m δ n C → L ≤ C := by
  constructor
  · intro hL C hC
    exact hL.trans ((leastSoftMissingBoundAt_inf hζ hξ hη hp₀ hω hβ h0 h1 n).2 C hC)
  · intro hL
    unfold softMissingBoundInf
    apply le_csInf (softMissingBounds_nonempty hζ hξ hη hβ h0 h1 n)
    intro C hC
    exact hL C hC

/-- The exact least value satisfies the existing linear/recurrence sandwich,
now without assuming in advance that a least bound exists. -/
theorem softMissingBoundInf_sandwich (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (hβ : 0 ≤ m.β) (h0 : 0 ≤ δ) (h1 : δ < 1)
    (n : ℕ) :
    n * (bitsLost δ / m.ζ) ≤ softMissingBoundInf m δ n ∧
      softMissingBoundInf m δ n ≤ wayPower m (bitsLost δ / m.ζ) 0 n :=
  leastSoftMissingBoundAt_sandwich hζ hξ hη hp₀ hω hβ h0 h1
    (leastSoftMissingBoundAt_inf hζ hξ hη hp₀ hω hβ h0 h1 n)

/-- At horizon two the exact least value lies between `2ε` and `2ε + 2βε`,
where `ε = bitsLost δ / ζ`. -/
theorem softMissingBoundInf_two_sandwich (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (hβ : 0 ≤ m.β) (h0 : 0 ≤ δ) (h1 : δ < 1) :
    2 * (bitsLost δ / m.ζ) ≤ softMissingBoundInf m δ 2 ∧
      softMissingBoundInf m δ 2 ≤
        2 * (bitsLost δ / m.ζ) + 2 * m.β * (bitsLost δ / m.ζ) := by
  have hε : 0 ≤ bitsLost δ / m.ζ := div_nonneg (bitsLost_nonneg h0 h1) hζ.le
  have h := softMissingBoundInf_sandwich hζ hξ hη hp₀ hω hβ h0 h1 2
  rw [wayPower_two_missing m hε] at h
  norm_num at h ⊢
  exact h

/-- With zero one-step and edge errors, both components of the one-sided
recurrence vanish at every horizon, for arbitrary `β` and `η`. -/
theorem wayPower_wayLevel_zero_errors (m : MetricPar) (n : ℕ) :
    wayPower m 0 0 n = 0 ∧ wayLevel m 0 0 n = 0 := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
      have hh : wayHalf m 0 0 (n + 1) = 0 := by
        change m.β * wayLevel m 0 0 n = 0
        rw [ih.2, mul_zero]
      constructor
      · rw [wayPower_succ, hh, ih.1]
        ring
      · rw [wayLevel_succ, hh, ih.1, ih.2]
        simp

/-- At zero missing share the exact least bound is zero at every horizon and
for every nonnegative softness. -/
theorem leastSoftMissingBoundAt_zero_delta (hζ : 0 < m.ζ) (hξ : 0 < m.ξ)
    (hη : 0 < m.η) (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (hβ : 0 ≤ m.β) (n : ℕ) :
    LeastSoftMissingBoundAt m 0 n 0 := by
  have hε : bitsLost 0 / m.ζ = 0 := by simp [bitsLost]
  constructor
  · have h := softMissingBoundAt_wayPower hζ hξ hη 0 hβ (by norm_num) (by norm_num) n
    rw [hε, (wayPower_wayLevel_zero_errors m n).1] at h
    exact h
  · intro C hC
    have hlower := softMissingBoundAt_linear_lower hζ hξ hη hp₀ hω
      (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) < 1) hC
    simpa [hε] using hlower

/-- Every least bound is strictly positive at a positive horizon and positive
missing share. -/
theorem leastSoftMissingBoundAt_pos_of_pos (hζ : 0 < m.ζ) (hξ : 0 < m.ξ)
    (hη : 0 < m.η) (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) {δ : ℝ}
    (hδ : 0 < δ) (h1 : δ < 1) {n : ℕ} (hn : 0 < n) {B : ℝ}
    (hB : LeastSoftMissingBoundAt m δ n B) : 0 < B := by
  have hlower := softMissingBoundAt_linear_lower hζ hξ hη hp₀ hω hδ.le h1 hB.1
  have hb : 0 < bitsLost δ := bitsLost_pos' hδ h1
  have hε : 0 < bitsLost δ / m.ζ := div_pos hb hζ
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hprod : 0 < (n : ℝ) * (bitsLost δ / m.ζ) := mul_pos hn' hε
  linarith

/-- A least fixed-horizon bound is zero exactly in the two degenerate cases:
there are no moves left, or no waypoints are missing. -/
theorem leastSoftMissingBoundAt_eq_zero_iff (hζ : 0 < m.ζ) (hξ : 0 < m.ξ)
    (hη : 0 < m.η) (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (hβ : 0 ≤ m.β)
    (h0 : 0 ≤ δ) (h1 : δ < 1) {n : ℕ} {B : ℝ}
    (hB : LeastSoftMissingBoundAt m δ n B) : B = 0 ↔ n = 0 ∨ δ = 0 := by
  constructor
  · intro hzero
    by_cases hn : n = 0
    · exact Or.inl hn
    by_cases hd : δ = 0
    · exact Or.inr hd
    exfalso
    have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    have hdpos : 0 < δ := lt_of_le_of_ne h0 (Ne.symm hd)
    have hpos := leastSoftMissingBoundAt_pos_of_pos hζ hξ hη hp₀ hω hdpos h1 hnpos hB
    linarith
  · rintro (rfl | rfl)
    · exact leastSoftMissingBoundAt_unique hB
        (leastSoftMissingBoundAt_zero hζ hξ hη hp₀ hω hβ h0 h1)
    · exact leastSoftMissingBoundAt_unique hB
        (leastSoftMissingBoundAt_zero_delta hζ hξ hη hp₀ hω hβ n)

/-- The infimum characterisation gives an unconditional zero classification for
the exact least value. -/
theorem softMissingBoundInf_eq_zero_iff (hζ : 0 < m.ζ) (hξ : 0 < m.ξ)
    (hη : 0 < m.η) (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (hβ : 0 ≤ m.β)
    (h0 : 0 ≤ δ) (h1 : δ < 1) (n : ℕ) :
    softMissingBoundInf m δ n = 0 ↔ n = 0 ∨ δ = 0 :=
  leastSoftMissingBoundAt_eq_zero_iff hζ hξ hη hp₀ hω hβ h0 h1
    (leastSoftMissingBoundAt_inf hζ hξ hη hp₀ hω hβ h0 h1 n)

/-- At zero missing share the infimum is exactly zero at every horizon. -/
theorem softMissingBoundInf_zero_delta (hζ : 0 < m.ζ) (hξ : 0 < m.ξ)
    (hη : 0 < m.η) (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (hβ : 0 ≤ m.β) (n : ℕ) :
    softMissingBoundInf m 0 n = 0 :=
  leastSoftMissingBoundAt_unique
    (leastSoftMissingBoundAt_inf (δ := 0) hζ hξ hη hp₀ hω hβ (by norm_num) (by norm_num) n)
    (leastSoftMissingBoundAt_zero_delta hζ hξ hη hp₀ hω hβ n)

/-- At horizon two, the exact least bound vanishes precisely when `δ = 0`. -/
theorem softMissingBoundInf_two_eq_zero_iff (hζ : 0 < m.ζ) (hξ : 0 < m.ξ)
    (hη : 0 < m.η) (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (hβ : 0 ≤ m.β)
    (h0 : 0 ≤ δ) (h1 : δ < 1) :
    softMissingBoundInf m δ 2 = 0 ↔ δ = 0 := by
  simpa using softMissingBoundInf_eq_zero_iff hζ hξ hη hp₀ hω hβ h0 h1 2

/-- At horizon two and positive missing share, the exact least bound is strictly
positive (indeed the sandwich also gives the quantitative lower bound `2ε`). -/
theorem softMissingBoundInf_two_pos (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (hβ : 0 ≤ m.β) {δ : ℝ}
    (hδ : 0 < δ) (h1 : δ < 1) : 0 < softMissingBoundInf m δ 2 :=
  leastSoftMissingBoundAt_pos_of_pos (n := 2) (B := softMissingBoundInf m δ 2)
    hζ hξ hη hp₀ hω hδ h1 (by norm_num)
    (leastSoftMissingBoundAt_inf hζ hξ hη hp₀ hω hβ hδ.le h1 2)

/-- At `δ = 0`, the one-sided horizon-two candidate is not merely valid but is
the exact least bound, for arbitrary nonnegative `β`. -/
theorem leastSoftMissingBoundAt_two_wayPower_zero_delta (hζ : 0 < m.ζ)
    (hξ : 0 < m.ξ) (hη : 0 < m.η) (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr)
    (hβ : 0 ≤ m.β) :
    LeastSoftMissingBoundAt m 0 2 (wayPower m (bitsLost 0 / m.ζ) 0 2) := by
  have hε : bitsLost 0 / m.ζ = 0 := by simp [bitsLost]
  have hway : wayPower m (bitsLost 0 / m.ζ) 0 2 = 0 := by
    rw [hε]
    exact (wayPower_wayLevel_zero_errors m 2).1
  rw [hway]
  exact leastSoftMissingBoundAt_zero_delta hζ hξ hη hp₀ hω hβ 2

/-- At `δ = 0`, the refined horizon-two candidate also collapses to the exact
least bound zero; the strict non-least theorem for positive `δ` therefore has a
sharp edge-case complement. -/
theorem leastSoftMissingBoundAt_two_powerRec_zero_delta (hζ : 0 < m.ζ)
    (hξ : 0 < m.ξ) (hη : 0 < m.η) (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr)
    (hβ : 0 ≤ m.β) :
    LeastSoftMissingBoundAt m 0 2 (powerRec m (bitsLost 0 / m.ζ) 0 0 2) := by
  have hε : bitsLost 0 / m.ζ = 0 := by simp [bitsLost]
  have hpow : powerRec m (bitsLost 0 / m.ζ) 0 0 2 = 0 := by
    rw [powerRec_two_missing, hε]
    ring
  rw [hpow]
  exact leastSoftMissingBoundAt_zero_delta hζ hξ hη hp₀ hω hβ 2

/-- At zero softness the infimum at horizon two has the exact linear value
`2 * bitsLost δ / ζ`. -/
theorem softMissingBoundInf_two_of_beta_eq_zero (hζ : 0 < m.ζ) (hξ : 0 < m.ξ)
    (hη : 0 < m.η) (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (hβ : m.β = 0)
    (h0 : 0 ≤ δ) (h1 : δ < 1) :
    softMissingBoundInf m δ 2 = 2 * (bitsLost δ / m.ζ) := by
  have h := leastSoftMissingBoundAt_unique
    (leastSoftMissingBoundAt_inf hζ hξ hη hp₀ hω (le_of_eq hβ.symm) h0 h1 2)
    (leastSoftMissingBoundAt_of_beta_eq_zero hζ hξ hη hp₀ hω hβ h0 h1 2)
  norm_num at h ⊢
  exact h

/-- At zero softness the one-sided horizon-two candidate is the exact least
bound. -/
theorem leastSoftMissingBoundAt_two_wayPower_of_beta_eq_zero (hζ : 0 < m.ζ)
    (hξ : 0 < m.ξ) (hη : 0 < m.η) (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr)
    (hβ : m.β = 0) (h0 : 0 ≤ δ) (h1 : δ < 1) :
    LeastSoftMissingBoundAt m δ 2 (wayPower m (bitsLost δ / m.ζ) 0 2) := by
  have hε : 0 ≤ bitsLost δ / m.ζ := div_nonneg (bitsLost_nonneg h0 h1) hζ.le
  have hway : wayPower m (bitsLost δ / m.ζ) 0 2 = 2 * (bitsLost δ / m.ζ) := by
    rw [wayPower_two_missing m hε, hβ]
    ring
  rw [hway]
  have h := leastSoftMissingBoundAt_of_beta_eq_zero hζ hξ hη hp₀ hω hβ h0 h1 2
  norm_num at h ⊢
  exact h

/-- At zero softness the refined horizon-two candidate is likewise the exact
least bound. -/
theorem leastSoftMissingBoundAt_two_powerRec_of_beta_eq_zero (hζ : 0 < m.ζ)
    (hξ : 0 < m.ξ) (hη : 0 < m.η) (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr)
    (hβ : m.β = 0) (h0 : 0 ≤ δ) (h1 : δ < 1) :
    LeastSoftMissingBoundAt m δ 2 (powerRec m (bitsLost δ / m.ζ) 0 0 2) := by
  have hpow : powerRec m (bitsLost δ / m.ζ) 0 0 2 = 2 * (bitsLost δ / m.ζ) := by
    rw [powerRec_two_missing, hβ]
    ring
  rw [hpow]
  have h := leastSoftMissingBoundAt_of_beta_eq_zero hζ hξ hη hp₀ hω hβ h0 h1 2
  norm_num at h ⊢
  exact h

/-- **Classification of the older horizon-two candidate.**  `powerRec_two_missing`
is least exactly in the degenerate cases `β = 0` or `δ = 0`.  In all positive
cases the existing strict one-sided improvement rules it out; conversely the
two degenerate cases collapse it to the proved exact linear/zero value. -/
theorem leastSoftMissingBoundAt_two_powerRec_iff (hζ : 0 < m.ζ) (hξ : 0 < m.ξ)
    (hη : 0 < m.η) (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (hβ : 0 ≤ m.β)
    (h0 : 0 ≤ δ) (h1 : δ < 1) :
    LeastSoftMissingBoundAt m δ 2 (powerRec m (bitsLost δ / m.ζ) 0 0 2) ↔
      m.β = 0 ∨ δ = 0 := by
  constructor
  · intro hleast
    by_cases hβ0 : m.β = 0
    · exact Or.inl hβ0
    by_cases hδ0 : δ = 0
    · exact Or.inr hδ0
    exfalso
    have hβpos : 0 < m.β := lt_of_le_of_ne hβ (Ne.symm hβ0)
    have hδpos : 0 < δ := lt_of_le_of_ne h0 (Ne.symm hδ0)
    exact (powerRec_two_valid_but_not_least hζ hξ hη δ hβpos hδpos h1).2 hleast
  · rintro (hβ0 | hδ0)
    · exact leastSoftMissingBoundAt_two_powerRec_of_beta_eq_zero
        hζ hξ hη hp₀ hω hβ0 h0 h1
    · subst δ
      exact leastSoftMissingBoundAt_two_powerRec_zero_delta hζ hξ hη hp₀ hω hβ

end SafeAgents.Rough.SoftMissingInfimum

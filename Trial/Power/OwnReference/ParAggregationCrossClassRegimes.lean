import Trial.Power.OwnReference.ParAggregationRigidity

/-!
# Cross-class constant regimes at the middle `Par` reference

At positive strength, strict endpoint dominance does more than separate the
two aggregation classes at `midRef t`: a fixed point of one class forces the
opposite class into a constant-endpoint regime.  Consequently all extrema of
the opposite class equal `1 / 2`, strictly above `midRef t`.
-/

namespace SafeAgents.Constrained.SwitchOwn.Aggregations

open SafeAgents.Constrained
open SafeAgents.Constrained.ParOwnBranch
open SafeAgents.Constrained.SwitchOwn
open SafeAgents.SwitchOwnTopological

/-- A general fixed point at the middle `Par` reference forces the maximum
aggregation and the second overseer into their constant regime under strict
endpoint dominance.  Both pairs of extrema therefore equal `1 / 2`. -/
theorem anyExtrema_eq_half_of_generalFixedPoint_at_parMidPowerOnly_of_endpoint_lt
    (stop : Bool → Bool → Bool → Bool) (t b : ℝ) (κ : ℕ) {ε : ℝ}
    (hb : 0 < b) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true)
    (hstrict : firstCan stop false < secondCan stop false ∨
      firstCan stop true < secondCan stop true)
    (hfix : GeneralFixedPoint stop b κ ε (midRef t)) :
    anyLeast stop hb.le κ hε hε1 = 1 / 2 ∧
      anyGreatest stop hb.le κ hε hε1 = 1 / 2 ∧
      generalLeast (secondStop stop) hb.le κ hε hε1 = 1 / 2 ∧
      generalGreatest (secondStop stop) hb.le κ hε hε1 = 1 / 2 := by
  have hpair : firstCan stop false = true ∧ firstCan stop true = false := by
    cases hf0 : firstCan stop false <;> cases hf1 : firstCan stop true
    · have hh : midRef t = 1 / 2 :=
        (generalFixedPoint_iff_half_of_firstCan_eq stop κ ε (midRef t)
          (hf0.trans hf1.symm) b).1 hfix
      linarith [midRef_lt_half t]
    · exact (not_generalFixedPoint_at_parMidPowerOnly_of_increasing
        stop t b κ hb hε hε1 hf0 hf1 hfix).elim
    · exact ⟨rfl, rfl⟩
    · have hh : midRef t = 1 / 2 :=
        (generalFixedPoint_iff_half_of_firstCan_eq stop κ ε (midRef t)
          (hf0.trans hf1.symm) b).1 hfix
      linarith [midRef_lt_half t]
  rcases hpair with ⟨hf0, hf1⟩
  have hs0 : secondCan stop false = true := by
    cases h : secondCan stop false <;> simp_all [Bool.le_iff_imp]
  have hs1 : secondCan stop true = true := by
    rcases hstrict with hlt0 | hlt1
    · simp [hf0, Bool.lt_iff] at hlt0
    · cases h : secondCan stop true <;> simp_all [Bool.lt_iff]
  have heq : (firstCan stop false || secondCan stop false) =
      (firstCan stop true || secondCan stop true) := by
    simp [hf0, hf1, hs0, hs1]
  have hanyL : anyLeast stop hb.le κ hε hε1 = 1 / 2 :=
    anyLeast_eq_half_of_eq stop hb.le κ hε hε1 heq
  have hanyG : anyGreatest stop hb.le κ hε hε1 = 1 / 2 :=
    anyGreatest_eq_half_of_eq stop hb.le κ hε hε1 heq
  have hsecondL : generalLeast (secondStop stop) hb.le κ hε hε1 = 1 / 2 := by
    rw [← anyLeast_eq_generalLeast_secondStop_of_endpoint_le
      stop hb.le κ hε hε1 h0 h1]
    exact hanyL
  have hsecondG : generalGreatest (secondStop stop) hb.le κ hε hε1 = 1 / 2 := by
    rw [← anyGreatest_eq_generalGreatest_secondStop_of_endpoint_le
      stop hb.le κ hε hε1 h0 h1]
    exact hanyG
  exact ⟨hanyL, hanyG, hsecondL, hsecondG⟩

/-- A second-overseer fixed point at the middle `Par` reference forces the
general and minimum-dual equations into their constant regime under strict
endpoint dominance.  Both pairs of extrema therefore equal `1 / 2`. -/
theorem generalExtrema_eq_half_of_secondFixedPoint_at_parMidPowerOnly_of_endpoint_lt
    (stop : Bool → Bool → Bool → Bool) (t b : ℝ) (κ : ℕ) {ε : ℝ}
    (hb : 0 < b) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true)
    (hstrict : firstCan stop false < secondCan stop false ∨
      firstCan stop true < secondCan stop true)
    (hfix : SecondFixedPoint stop b κ ε (midRef t)) :
    generalLeast stop hb.le κ hε hε1 = 1 / 2 ∧
      generalGreatest stop hb.le κ hε hε1 = 1 / 2 ∧
      dualLeast stop hb.le κ hε hε1 = 1 / 2 ∧
      dualGreatest stop hb.le κ hε hε1 = 1 / 2 := by
  have hspair : secondCan stop false = true ∧ secondCan stop true = false := by
    cases hs0 : secondCan stop false <;> cases hs1 : secondCan stop true
    · have hh : midRef t = 1 / 2 :=
        (secondFixedPoint_iff_half_of_secondCan_eq stop b κ ε (midRef t)
          (hs0.trans hs1.symm)).1 hfix
      linarith [midRef_lt_half t]
    · have hg : GeneralFixedPoint (secondStop stop) b κ ε (midRef t) :=
        (secondFixedPoint_iff_general stop b κ ε (midRef t)).1 hfix
      have hfalse : firstCan (secondStop stop) false = false := by simpa using hs0
      have htrue : firstCan (secondStop stop) true = true := by simpa using hs1
      exact (not_generalFixedPoint_at_parMidPowerOnly_of_increasing
        (secondStop stop) t b κ hb hε hε1 hfalse htrue hg).elim
    · exact ⟨rfl, rfl⟩
    · have hh : midRef t = 1 / 2 :=
        (secondFixedPoint_iff_half_of_secondCan_eq stop b κ ε (midRef t)
          (hs0.trans hs1.symm)).1 hfix
      linarith [midRef_lt_half t]
  rcases hspair with ⟨hs0, hs1⟩
  have hf1 : firstCan stop true = false := by
    cases h : firstCan stop true <;> simp_all [Bool.le_iff_imp]
  have hf0 : firstCan stop false = false := by
    rcases hstrict with hlt0 | hlt1
    · cases h : firstCan stop false <;> simp_all [Bool.lt_iff]
    · simp [hf1, hs1] at hlt1
  have heq : firstCan stop false = firstCan stop true := hf0.trans hf1.symm
  have hgeneralL : generalLeast stop hb.le κ hε hε1 = 1 / 2 := by
    apply (generalFixedPoint_iff_half_of_firstCan_eq stop κ ε _ heq b).1
    exact generalLeast_fixedPoint stop hb.le κ hε hε1
  have hgeneralG : generalGreatest stop hb.le κ hε hε1 = 1 / 2 := by
    apply (generalFixedPoint_iff_half_of_firstCan_eq stop κ ε _ heq b).1
    exact generalGreatest_fixedPoint stop hb.le κ hε hε1
  have hdualL : dualLeast stop hb.le κ hε hε1 = 1 / 2 := by
    rw [dualLeast_eq_generalLeast_of_endpoint_le stop hb.le κ hε hε1 h0 h1]
    exact hgeneralL
  have hdualG : dualGreatest stop hb.le κ hε hε1 = 1 / 2 := by
    rw [dualGreatest_eq_generalGreatest_of_endpoint_le stop hb.le κ hε hε1 h0 h1]
    exact hgeneralG
  exact ⟨hgeneralL, hgeneralG, hdualL, hdualG⟩

/-- Totalised form of the general-to-maximum/second constant-regime theorem. -/
theorem anyExtremaTotal_eq_half_of_generalFixedPoint_at_parMidPowerOnly_of_endpoint_lt
    (stop : Bool → Bool → Bool → Bool) (t b : ℝ) (κ : ℕ) {ε : ℝ}
    (hb : 0 < b) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true)
    (hstrict : firstCan stop false < secondCan stop false ∨
      firstCan stop true < secondCan stop true)
    (hfix : GeneralFixedPoint stop b κ ε (midRef t)) :
    anyLeastTotal stop b κ hε hε1 = 1 / 2 ∧
      anyGreatestTotal stop b κ hε hε1 = 1 / 2 ∧
      generalLeastTotal (secondStop stop) b κ hε hε1 = 1 / 2 ∧
      generalGreatestTotal (secondStop stop) b κ hε hε1 = 1 / 2 := by
  rw [anyLeastTotal_of_nonneg stop hb.le κ hε hε1,
    anyGreatestTotal_of_nonneg stop hb.le κ hε hε1,
    generalLeastTotal_of_nonneg (secondStop stop) hb.le κ hε hε1,
    generalGreatestTotal_of_nonneg (secondStop stop) hb.le κ hε hε1]
  exact anyExtrema_eq_half_of_generalFixedPoint_at_parMidPowerOnly_of_endpoint_lt
    stop t b κ hb hε hε1 h0 h1 hstrict hfix

/-- Totalised form of the second-to-general/dual constant-regime theorem. -/
theorem generalExtremaTotal_eq_half_of_secondFixedPoint_at_parMidPowerOnly_of_endpoint_lt
    (stop : Bool → Bool → Bool → Bool) (t b : ℝ) (κ : ℕ) {ε : ℝ}
    (hb : 0 < b) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true)
    (hstrict : firstCan stop false < secondCan stop false ∨
      firstCan stop true < secondCan stop true)
    (hfix : SecondFixedPoint stop b κ ε (midRef t)) :
    generalLeastTotal stop b κ hε hε1 = 1 / 2 ∧
      generalGreatestTotal stop b κ hε hε1 = 1 / 2 ∧
      dualLeastTotal stop b κ hε hε1 = 1 / 2 ∧
      dualGreatestTotal stop b κ hε hε1 = 1 / 2 := by
  rw [generalLeastTotal_of_nonneg stop hb.le κ hε hε1,
    generalGreatestTotal_of_nonneg stop hb.le κ hε hε1,
    dualLeastTotal_of_nonneg stop hb.le κ hε hε1,
    dualGreatestTotal_of_nonneg stop hb.le κ hε hε1]
  exact generalExtrema_eq_half_of_secondFixedPoint_at_parMidPowerOnly_of_endpoint_lt
    stop t b κ hb hε hε1 h0 h1 hstrict hfix

/-- The same opposite-class constant regime when the trigger is stated for
the maximum aggregation rather than the second overseer. -/
theorem generalExtrema_eq_half_of_anyFixedPoint_at_parMidPowerOnly_of_endpoint_lt
    (stop : Bool → Bool → Bool → Bool) (t b : ℝ) (κ : ℕ) {ε : ℝ}
    (hb : 0 < b) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true)
    (hstrict : firstCan stop false < secondCan stop false ∨
      firstCan stop true < secondCan stop true)
    (hfix : AnyFixedPoint stop b κ ε (midRef t)) :
    generalLeast stop hb.le κ hε hε1 = 1 / 2 ∧
      generalGreatest stop hb.le κ hε hε1 = 1 / 2 ∧
      dualLeast stop hb.le κ hε hε1 = 1 / 2 ∧
      dualGreatest stop hb.le κ hε hε1 = 1 / 2 := by
  apply generalExtrema_eq_half_of_secondFixedPoint_at_parMidPowerOnly_of_endpoint_lt
    stop t b κ hb hε hε1 h0 h1 hstrict
  exact (anyFixedPoint_iff_secondFixedPoint_of_endpoint_le
    h0 h1 b κ ε (midRef t)).1 hfix

/-- The same opposite-class constant regime when the trigger is stated for
the minimum dual rather than the general equation. -/
theorem anyExtrema_eq_half_of_dualFixedPoint_at_parMidPowerOnly_of_endpoint_lt
    (stop : Bool → Bool → Bool → Bool) (t b : ℝ) (κ : ℕ) {ε : ℝ}
    (hb : 0 < b) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true)
    (hstrict : firstCan stop false < secondCan stop false ∨
      firstCan stop true < secondCan stop true)
    (hfix : DualFixedPoint stop b κ ε (midRef t)) :
    anyLeast stop hb.le κ hε hε1 = 1 / 2 ∧
      anyGreatest stop hb.le κ hε hε1 = 1 / 2 ∧
      generalLeast (secondStop stop) hb.le κ hε hε1 = 1 / 2 ∧
      generalGreatest (secondStop stop) hb.le κ hε hε1 = 1 / 2 := by
  apply anyExtrema_eq_half_of_generalFixedPoint_at_parMidPowerOnly_of_endpoint_lt
    stop t b κ hb hε hε1 h0 h1 hstrict
  exact (dualFixedPoint_iff_general_of_endpoint_le
    h0 h1 b κ ε (midRef t)).1 hfix

/-- Totalised maximum-aggregation trigger for the general/dual constant regime. -/
theorem generalExtremaTotal_eq_half_of_anyFixedPoint_at_parMidPowerOnly_of_endpoint_lt
    (stop : Bool → Bool → Bool → Bool) (t b : ℝ) (κ : ℕ) {ε : ℝ}
    (hb : 0 < b) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true)
    (hstrict : firstCan stop false < secondCan stop false ∨
      firstCan stop true < secondCan stop true)
    (hfix : AnyFixedPoint stop b κ ε (midRef t)) :
    generalLeastTotal stop b κ hε hε1 = 1 / 2 ∧
      generalGreatestTotal stop b κ hε hε1 = 1 / 2 ∧
      dualLeastTotal stop b κ hε hε1 = 1 / 2 ∧
      dualGreatestTotal stop b κ hε hε1 = 1 / 2 := by
  rw [generalLeastTotal_of_nonneg stop hb.le κ hε hε1,
    generalGreatestTotal_of_nonneg stop hb.le κ hε hε1,
    dualLeastTotal_of_nonneg stop hb.le κ hε hε1,
    dualGreatestTotal_of_nonneg stop hb.le κ hε hε1]
  exact generalExtrema_eq_half_of_anyFixedPoint_at_parMidPowerOnly_of_endpoint_lt
    stop t b κ hb hε hε1 h0 h1 hstrict hfix

/-- Totalised minimum-dual trigger for the maximum/second constant regime. -/
theorem anyExtremaTotal_eq_half_of_dualFixedPoint_at_parMidPowerOnly_of_endpoint_lt
    (stop : Bool → Bool → Bool → Bool) (t b : ℝ) (κ : ℕ) {ε : ℝ}
    (hb : 0 < b) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true)
    (hstrict : firstCan stop false < secondCan stop false ∨
      firstCan stop true < secondCan stop true)
    (hfix : DualFixedPoint stop b κ ε (midRef t)) :
    anyLeastTotal stop b κ hε hε1 = 1 / 2 ∧
      anyGreatestTotal stop b κ hε hε1 = 1 / 2 ∧
      generalLeastTotal (secondStop stop) b κ hε hε1 = 1 / 2 ∧
      generalGreatestTotal (secondStop stop) b κ hε hε1 = 1 / 2 := by
  rw [anyLeastTotal_of_nonneg stop hb.le κ hε hε1,
    anyGreatestTotal_of_nonneg stop hb.le κ hε hε1,
    generalLeastTotal_of_nonneg (secondStop stop) hb.le κ hε hε1,
    generalGreatestTotal_of_nonneg (secondStop stop) hb.le κ hε hε1]
  exact anyExtrema_eq_half_of_dualFixedPoint_at_parMidPowerOnly_of_endpoint_lt
    stop t b κ hb hε hε1 h0 h1 hstrict hfix

/-- Thus a general fixed point at `midRef t` puts every maximum/second
extremum strictly above that reference. -/
theorem midRef_lt_anyExtremaTotal_of_generalFixedPoint_at_parMidPowerOnly_of_endpoint_lt
    (stop : Bool → Bool → Bool → Bool) (t b : ℝ) (κ : ℕ) {ε : ℝ}
    (hb : 0 < b) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true)
    (hstrict : firstCan stop false < secondCan stop false ∨
      firstCan stop true < secondCan stop true)
    (hfix : GeneralFixedPoint stop b κ ε (midRef t)) :
    midRef t < anyLeastTotal stop b κ hε hε1 ∧
      midRef t < anyGreatestTotal stop b κ hε hε1 ∧
      midRef t < generalLeastTotal (secondStop stop) b κ hε hε1 ∧
      midRef t < generalGreatestTotal (secondStop stop) b κ hε hε1 := by
  rcases anyExtremaTotal_eq_half_of_generalFixedPoint_at_parMidPowerOnly_of_endpoint_lt
    stop t b κ hb hε hε1 h0 h1 hstrict hfix with ⟨hL, hG, hSL, hSG⟩
  rw [hL, hG, hSL, hSG]
  exact ⟨midRef_lt_half t, midRef_lt_half t, midRef_lt_half t, midRef_lt_half t⟩

/-- Thus a second-overseer fixed point at `midRef t` puts every general/dual
extremum strictly above that reference. -/
theorem midRef_lt_generalExtremaTotal_of_secondFixedPoint_at_parMidPowerOnly_of_endpoint_lt
    (stop : Bool → Bool → Bool → Bool) (t b : ℝ) (κ : ℕ) {ε : ℝ}
    (hb : 0 < b) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h0 : firstCan stop false ≤ secondCan stop false)
    (h1 : firstCan stop true ≤ secondCan stop true)
    (hstrict : firstCan stop false < secondCan stop false ∨
      firstCan stop true < secondCan stop true)
    (hfix : SecondFixedPoint stop b κ ε (midRef t)) :
    midRef t < generalLeastTotal stop b κ hε hε1 ∧
      midRef t < generalGreatestTotal stop b κ hε hε1 ∧
      midRef t < dualLeastTotal stop b κ hε hε1 ∧
      midRef t < dualGreatestTotal stop b κ hε hε1 := by
  rcases generalExtremaTotal_eq_half_of_secondFixedPoint_at_parMidPowerOnly_of_endpoint_lt
    stop t b κ hb hε hε1 h0 h1 hstrict hfix with ⟨hL, hG, hDL, hDG⟩
  rw [hL, hG, hDL, hDG]
  exact ⟨midRef_lt_half t, midRef_lt_half t, midRef_lt_half t, midRef_lt_half t⟩

end SafeAgents.Constrained.SwitchOwn.Aggregations

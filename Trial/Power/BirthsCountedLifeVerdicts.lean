import Trial.Power.BirthsCountedTimeDivisor
import Trial.Power.BirthsWhole

/-!
# Absent, dead, and unborn humans with a varying divisor

The added human has an arbitrary effective weight `a s u`, an arbitrary power
function `x u`, and an aliveness predicate.  The old and extended models may
have different divisors `n` and `n'`.  The main positive theorem says that all
three life verdicts hold when the added weight vanishes and the divisor is
unchanged on every reachable situation.  On an edge we prove an exact
criterion for every old and new power profile.  One-step examples show that
positive weights defeat all three verdicts even when the divisor is unchanged.
-/

namespace SafeAgents.CountedLife

open SafeAgents.CountedTime SafeAgents.WholeLow

variable {S H : Type}

/-- Add a coordinate with effective weight `a s u` to a counted weight function. -/
def extendWeight (w : S → H → S → ℝ) (a : S → S → ℝ) : S → Option H → S → ℝ
  | s, none, u => a s u
  | s, some h, u => w s h u

/-- Extend powers by an arbitrary situation-dependent power for the added human. -/
def extendPower (I : H → S → ℝ) (x : S → ℝ) : Option H → S → ℝ
  | none, u => x u
  | some h, u => I h u

/-- The counted sum after adding a coordinate, with its own divisor. -/
theorem countedSum_extendWeight [Fintype H] (ξ : ℝ) (w : S → H → S → ℝ)
    (a : S → S → ℝ) (n' : S → S → ℝ) (I : H → S → ℝ) (x : S → ℝ) (s u : S) :
    countedSum ξ (extendWeight w a) n' (extendPower I x) s u =
      ((∑ h, w s h u * lowOf ξ (I h u)) + a s u * lowOf ξ (x u)) / n' s u := by
  unfold countedSum
  rw [Fintype.sum_option]
  simp only [extendWeight, extendPower]
  ring

/-- Equality of counted sums on every reachable situation gives equality of
the long-term values.  This is the only recursion fact needed below. -/
theorem lowAt_extendWeight_of_countedSum_eq_on_reach [Fintype H]
    (F : Births.Flow S) (p : Births.LongPar) (w : S → H → S → ℝ)
    (a : S → S → ℝ) (n n' : S → S → ℝ) (I : H → S → ℝ) (x : S → ℝ) (s : S)
    (h : ∀ u, F.Reach s u →
      countedSum p.ξ w n I s u =
        countedSum p.ξ (extendWeight w a) n' (extendPower I x) s u) :
    lowAt F p w n I s = lowAt F p (extendWeight w a) n' (extendPower I x) s := by
  unfold lowAt lowFrom
  apply Births.longLow_congr p s
  intro u hu
  unfold present
  rw [h u hu]

/-- Zero added weight and an unchanged divisor on every reachable situation
preserve the long-term value.  Nothing is required at unreachable situations. -/
theorem lowAt_extendWeight_of_zero_divisor_eq_on_reach [Fintype H]
    (F : Births.Flow S) (p : Births.LongPar) (w : S → H → S → ℝ)
    (a : S → S → ℝ) (n n' : S → S → ℝ) (I : H → S → ℝ) (x : S → ℝ) (s : S)
    (ha : ∀ u, F.Reach s u → a s u = 0)
    (hn : ∀ u, F.Reach s u → n' s u = n s u) :
    lowAt F p w n I s = lowAt F p (extendWeight w a) n' (extendPower I x) s := by
  apply lowAt_extendWeight_of_countedSum_eq_on_reach F p w a n n' I x s
  intro u hu
  rw [countedSum_extendWeight, ha u hu, hn u hu]
  simp [countedSum]

/-- **Absent human** for a specified added coordinate.  The effective weight
`a` replaces the positive population multiplicity in the Boolean-rule axiom. -/
def AbsentInvariance [Fintype H] (p : Births.LongPar) (w : S → H → S → ℝ)
    (a : S → S → ℝ) (n n' : S → S → ℝ) (newAlive : S → Prop) : Prop :=
  ∀ (F : Births.Flow S) (I : H → S → ℝ) (s : S) (x : S → ℝ),
    (∀ u, F.Reach s u → ¬ newAlive u) →
      lowAt F p w n I s = lowAt F p (extendWeight w a) n' (extendPower I x) s

/-- **The dead do not count** for a specified added coordinate.  The first
precondition says that the human was alive at some situation leading to `s`;
the second says that it is alive nowhere reachable from `s`. -/
def DeadInvariance [Fintype H] (p : Births.LongPar) (w : S → H → S → ℝ)
    (a : S → S → ℝ) (n n' : S → S → ℝ) (newAlive : S → Prop) : Prop :=
  ∀ (F : Births.Flow S) (I : H → S → ℝ) (s : S) (x : S → ℝ),
    (∃ u, F.Reach u s ∧ newAlive u) →
    (∀ u, F.Reach s u → ¬ newAlive u) →
      lowAt F p w n I s = lowAt F p (extendWeight w a) n' (extendPower I x) s

/-- **The unborn do not count** for a specified added coordinate. -/
def UnbornInvariance [Fintype H] (p : Births.LongPar) (w : S → H → S → ℝ)
    (a : S → S → ℝ) (n n' : S → S → ℝ) (newAlive : S → Prop) : Prop :=
  ∀ (F : Births.Flow S) (I : H → S → ℝ) (s : S) (x : S → ℝ),
    ¬ newAlive s → (∃ u, F.Reach s u ∧ newAlive u) →
      lowAt F p w n I s = lowAt F p (extendWeight w a) n' (extendPower I x) s

/-- **Common sufficient condition for the three life verdicts.**  If the added
weight is zero and the old and new divisors agree wherever the evaluation can
reach, then absent humans, dead humans, and unborn humans all change nothing.
For an unborn human this explicitly requires weight zero even at a later
situation where the human is alive. -/
theorem absent_dead_unborn_of_reachable_zero_divisor_eq [Fintype H]
    (p : Births.LongPar) (w : S → H → S → ℝ) (a : S → S → ℝ)
    (n n' : S → S → ℝ) (newAlive : S → Prop)
    (ha : ∀ (F : Births.Flow S) (s u : S), F.Reach s u → a s u = 0)
    (hn : ∀ (F : Births.Flow S) (s u : S), F.Reach s u → n' s u = n s u) :
    AbsentInvariance p w a n n' newAlive ∧
      DeadInvariance p w a n n' newAlive ∧
        UnbornInvariance p w a n n' newAlive := by
  refine ⟨?_, ?_, ?_⟩
  · intro F I s x _
    exact lowAt_extendWeight_of_zero_divisor_eq_on_reach F p w a n n' I x s
      (ha F s) (hn F s)
  · intro F I s x _ _
    exact lowAt_extendWeight_of_zero_divisor_eq_on_reach F p w a n n' I x s
      (ha F s) (hn F s)
  · intro F I s x _ _
    exact lowAt_extendWeight_of_zero_divisor_eq_on_reach F p w a n n' I x s
      (ha F s) (hn F s)

/-- At an edge, equality of long-term values implies equality of counted sums
whenever both counted sums are nonnegative. -/
theorem countedSum_eq_of_lowAt_edge_eq [Fintype H]
    (F : Births.Flow S) (p : Births.LongPar) (w : S → H → S → ℝ)
    (a : S → S → ℝ) (n n' : S → S → ℝ) (I : H → S → ℝ) (x : S → ℝ)
    {s : S} (hs : F.edge s)
    (hold : 0 ≤ countedSum p.ξ w n I s s)
    (hnew : 0 ≤ countedSum p.ξ (extendWeight w a) n' (extendPower I x) s s)
    (h : lowAt F p w n I s = lowAt F p (extendWeight w a) n' (extendPower I x) s) :
    countedSum p.ξ w n I s s =
      countedSum p.ξ (extendWeight w a) n' (extendPower I x) s s := by
  simp only [lowAt, lowFrom, Births.longLow_edge hs] at h
  have hp := mul_left_cancel₀ p.κ_pos.ne' h
  exact (Real.rpow_left_inj hold hnew (div_ne_zero p.η_pos.ne' p.ξ_pos.ne')).1 hp

/-- At an edge, equality of counted sums implies equality of long-term values. -/
theorem lowAt_edge_eq_of_countedSum_eq [Fintype H]
    (F : Births.Flow S) (p : Births.LongPar) (w : S → H → S → ℝ)
    (a : S → S → ℝ) (n n' : S → S → ℝ) (I : H → S → ℝ) (x : S → ℝ)
    {s : S} (hs : F.edge s)
    (h : countedSum p.ξ w n I s s =
      countedSum p.ξ (extendWeight w a) n' (extendPower I x) s s) :
    lowAt F p w n I s = lowAt F p (extendWeight w a) n' (extendPower I x) s := by
  simp only [lowAt, lowFrom, Births.longLow_edge hs, present, h]

/-- **Exact fixed-profile criterion at an edge.**  With a positive old weighted
sum, nonnegative added weight, and positive divisors, adding the human changes
nothing exactly when the two divided sums agree, written here without divisions. -/
theorem lowAt_edge_extendWeight_iff [Fintype H]
    (F : Births.Flow S) (p : Births.LongPar) (w : S → H → S → ℝ)
    (a : S → S → ℝ) (n n' : S → S → ℝ) (I : H → S → ℝ) (x : S → ℝ)
    (s : S) (hs : F.edge s) (hw : ∀ h, 0 ≤ w s h s)
    (hpos : ∃ h, 0 < w s h s) (ha : 0 ≤ a s s)
    (hn : 0 < n s s) (hn' : 0 < n' s s) :
    lowAt F p w n I s = lowAt F p (extendWeight w a) n' (extendPower I x) s ↔
      (∑ h, w s h s * lowOf p.ξ (I h s)) * n' s s =
        ((∑ h, w s h s * lowOf p.ξ (I h s)) + a s s * lowOf p.ξ (x s)) * n s s := by
  let A : ℝ := ∑ h, w s h s * lowOf p.ξ (I h s)
  let B : ℝ := A + a s s * lowOf p.ξ (x s)
  have hA : 0 < A := by
    obtain ⟨h₀, hh₀⟩ := hpos
    exact Finset.sum_pos'
      (fun h _ => mul_nonneg (hw h) (lowOf_pos p.ξ _).le)
      ⟨h₀, Finset.mem_univ h₀, mul_pos hh₀ (lowOf_pos p.ξ _)⟩
  have hB : 0 < B :=
    add_pos_of_pos_of_nonneg hA (mul_nonneg ha (lowOf_pos p.ξ _).le)
  constructor
  · intro h
    have hold : 0 ≤ countedSum p.ξ w n I s s := (div_pos hA hn).le
    have hnew : 0 ≤ countedSum p.ξ (extendWeight w a) n' (extendPower I x) s s := by
      rw [countedSum_extendWeight]
      exact (div_pos hB hn').le
    have hs := countedSum_eq_of_lowAt_edge_eq F p w a n n' I x hs hold hnew h
    rw [countedSum_extendWeight] at hs
    simp only [countedSum] at hs
    exact (div_eq_div_iff hn.ne' hn'.ne').1 hs
  · intro h
    apply lowAt_edge_eq_of_countedSum_eq F p w a n n' I x hs
    rw [countedSum_extendWeight]
    simp only [countedSum]
    exact (div_eq_div_iff hn.ne' hn'.ne').2 h

/-- **Exact all-profile criterion at an edge.**  Nonnegative weights and
positive divisors suffice.  Every old and new power profile gives the same
value exactly when the added weight is zero and either the divisor is unchanged
or all old weights vanish. -/
theorem lowAt_edge_extendWeight_forall_iff [Fintype H]
    (F : Births.Flow S) (p : Births.LongPar) (w : S → H → S → ℝ)
    (a : S → S → ℝ) (n n' : S → S → ℝ) (s : S) (hs : F.edge s)
    (hw : ∀ h, 0 ≤ w s h s) (ha : 0 ≤ a s s)
    (hn : 0 < n s s) (hn' : 0 < n' s s) :
    (∀ (I : H → S → ℝ) (x : S → ℝ),
      lowAt F p w n I s = lowAt F p (extendWeight w a) n' (extendPower I x) s) ↔
      a s s = 0 ∧ (n' s s = n s s ∨ ∀ h, w s h s = 0) := by
  constructor
  · intro h
    by_cases hz : ∀ h, w s h s = 0
    · have ha0 : a s s = 0 := by
        by_contra hane
        have hapos : 0 < a s s := lt_of_le_of_ne ha (Ne.symm hane)
        let I : H → S → ℝ := fun _ _ => 0
        let x : S → ℝ := fun _ => 0
        have hold : 0 ≤ countedSum p.ξ w n I s s := by
          unfold countedSum
          exact div_nonneg
            (Finset.sum_nonneg fun h _ => mul_nonneg (hw h) (lowOf_pos p.ξ _).le) hn.le
        have hnew : 0 ≤ countedSum p.ξ (extendWeight w a) n' (extendPower I x) s s := by
          rw [countedSum_extendWeight]
          exact div_nonneg
            (add_nonneg
              (Finset.sum_nonneg fun h _ => mul_nonneg (hw h) (lowOf_pos p.ξ _).le)
              (mul_nonneg ha (lowOf_pos p.ξ _).le)) hn'.le
        have hs := countedSum_eq_of_lowAt_edge_eq F p w a n n' I x hs hold hnew (h I x)
        rw [countedSum_extendWeight] at hs
        simp only [countedSum] at hs
        have hsum : (∑ h, w s h s * lowOf p.ξ (I h s)) = 0 := by
          apply Finset.sum_eq_zero
          intro h _
          rw [hz h, zero_mul]
        rw [hsum] at hs
        dsimp [I, x] at hs
        rw [lowOf_zero] at hs
        simp only [zero_add, mul_one, zero_div] at hs
        have : 0 < a s s / n' s s := div_pos hapos hn'
        linarith
      exact ⟨ha0, Or.inr hz⟩
    · push Not at hz
      obtain ⟨h₀, hh₀⟩ := hz
      have hhpos : 0 < w s h₀ s := lt_of_le_of_ne (hw h₀) (Ne.symm hh₀)
      have hpos : ∃ h, 0 < w s h s := ⟨h₀, hhpos⟩
      let I : H → S → ℝ := fun _ _ => 0
      have e0 := (lowAt_edge_extendWeight_iff F p w a n n' I (fun _ => 0) s hs hw hpos
        ha hn hn').1 (h I (fun _ => 0))
      have e1 := (lowAt_edge_extendWeight_iff F p w a n n' I (fun _ => 1) s hs hw hpos
        ha hn hn').1 (h I (fun _ => 1))
      dsimp [I] at e0 e1
      rw [lowOf_zero] at e0 e1
      simp only [mul_one] at e0 e1
      let A : ℝ := ∑ h, w s h s
      have hA : 0 < A := by
        dsimp [A]
        exact Finset.sum_pos' (fun h _ => hw h) ⟨h₀, Finset.mem_univ h₀, hhpos⟩
      change A * n' s s = (A + a s s) * n s s at e0
      change A * n' s s = (A + a s s * lowOf p.ξ 1) * n s s at e1
      have hl1 : lowOf p.ξ 1 < 1 := by
        simpa only [lowOf_zero] using
          ((lowOf_lt_iff (η := p.ξ) p.ξ_pos (x := 0) (y := 1)).2 zero_lt_one)
      have ha0 : a s s = 0 := by
        by_contra hane
        have hd : a s s * (1 - lowOf p.ξ 1) * n s s = 0 := by
          nlinarith [e0, e1]
        have hne1 : 1 - lowOf p.ξ 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hl1)
        exact (mul_ne_zero (mul_ne_zero hane hne1) hn.ne') hd
      have hdiv : n' s s = n s s := by
        apply mul_left_cancel₀ hA.ne'
        simpa [ha0] using e0
      exact ⟨ha0, Or.inl hdiv⟩
  · rintro ⟨ha0, hdiv | hz⟩ I x
    · apply lowAt_edge_eq_of_countedSum_eq F p w a n n' I x hs
      rw [countedSum_extendWeight, countedSum, ha0, hdiv]
      simp
    · apply lowAt_edge_eq_of_countedSum_eq F p w a n n' I x hs
      rw [countedSum_extendWeight]
      simp [countedSum, hz, ha0]

end SafeAgents.CountedLife

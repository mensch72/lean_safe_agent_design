import Trial.Power.BirthsCountedLifeVerdicts

/-!
# Exact divisor criteria for life invariance over time

The edge-only criterion in `BirthsCountedLifeVerdicts` sees only the diagonal
pair `(s, s)`.  This file isolates an arbitrary reachable pair `(s, u)` with a
one-step flow.  The resulting condition is pointwise: the added effective
weight must vanish, and either the divisor is unchanged or every old weight is
zero.  For absent humans this condition is necessary as well as sufficient.
-/

namespace SafeAgents.CountedLife.DivisorClassification

open SafeAgents.CountedTime SafeAgents.WholeLow

variable {S H : Type}

/-- The exact local condition for an added coordinate to be invisible for every
old and new power profile. -/
def CompatibleAt (w : S → H → S → ℝ) (a : S → S → ℝ)
    (n n' : S → S → ℝ) (s u : S) : Prop :=
  a s u = 0 ∧ (n' s u = n s u ∨ ∀ h, w s h u = 0)

/-- The local condition makes the two counted sums equal, without any
assumption on the flow. -/
theorem countedSum_eq_of_compatibleAt [Fintype H]
    (p : Births.LongPar) (w : S → H → S → ℝ) (a : S → S → ℝ)
    (n n' : S → S → ℝ) (I : H → S → ℝ) (x : S → ℝ) (s u : S)
    (h : CompatibleAt w a n n' s u) :
    countedSum p.ξ w n I s u =
      countedSum p.ξ (CountedLife.extendWeight w a) n'
        (CountedLife.extendPower I x) s u := by
  rcases h with ⟨ha, hdiv | hz⟩
  · rw [CountedLife.countedSum_extendWeight, countedSum, ha, hdiv]
    simp
  · rw [CountedLife.countedSum_extendWeight]
    have hsum : (∑ h, w s h u * lowOf p.ξ (I h u)) = 0 := by
      apply Finset.sum_eq_zero
      intro h _
      rw [hz h, zero_mul]
    simp [countedSum, hsum, ha]

/-- At an edge, equality of values evaluated from an earlier situation implies
equality of the two counted sums, whenever both are nonnegative. -/
theorem countedSum_eq_of_lowFrom_edge_eq [Fintype H]
    (F : Births.Flow S) (p : Births.LongPar) (w : S → H → S → ℝ)
    (a : S → S → ℝ) (n n' : S → S → ℝ) (I : H → S → ℝ) (x : S → ℝ)
    {s u : S} (hu : F.edge u)
    (hold : 0 ≤ countedSum p.ξ w n I s u)
    (hnew : 0 ≤ countedSum p.ξ (CountedLife.extendWeight w a) n'
      (CountedLife.extendPower I x) s u)
    (h : lowFrom F p w n I s u =
      lowFrom F p (CountedLife.extendWeight w a) n'
        (CountedLife.extendPower I x) s u) :
    countedSum p.ξ w n I s u =
      countedSum p.ξ (CountedLife.extendWeight w a) n'
        (CountedLife.extendPower I x) s u := by
  simp only [lowFrom, Births.longLow_edge hu] at h
  have hp := mul_left_cancel₀ p.κ_pos.ne' h
  exact (Real.rpow_left_inj hold hnew (div_ne_zero p.η_pos.ne' p.ξ_pos.ne')).1 hp

/-- At an edge, equality of counted sums gives equality of values evaluated
from an earlier situation. -/
theorem lowFrom_edge_eq_of_countedSum_eq [Fintype H]
    (F : Births.Flow S) (p : Births.LongPar) (w : S → H → S → ℝ)
    (a : S → S → ℝ) (n n' : S → S → ℝ) (I : H → S → ℝ) (x : S → ℝ)
    {s u : S} (hu : F.edge u)
    (h : countedSum p.ξ w n I s u =
      countedSum p.ξ (CountedLife.extendWeight w a) n'
        (CountedLife.extendPower I x) s u) :
    lowFrom F p w n I s u =
      lowFrom F p (CountedLife.extendWeight w a) n'
        (CountedLife.extendPower I x) s u := by
  simp only [lowFrom, Births.longLow_edge hu, present, h]

/-- **Exact fixed-profile criterion at an edge, for an arbitrary earlier
evaluation.**  This is the `lowFrom` analogue of
`lowAt_edge_extendWeight_iff`. -/
theorem lowFrom_edge_extendWeight_iff [Fintype H]
    (F : Births.Flow S) (p : Births.LongPar) (w : S → H → S → ℝ)
    (a : S → S → ℝ) (n n' : S → S → ℝ) (I : H → S → ℝ) (x : S → ℝ)
    (s u : S) (hu : F.edge u) (hw : ∀ h, 0 ≤ w s h u)
    (hpos : ∃ h, 0 < w s h u) (ha : 0 ≤ a s u)
    (hn : 0 < n s u) (hn' : 0 < n' s u) :
    lowFrom F p w n I s u =
        lowFrom F p (CountedLife.extendWeight w a) n'
          (CountedLife.extendPower I x) s u ↔
      (∑ h, w s h u * lowOf p.ξ (I h u)) * n' s u =
        ((∑ h, w s h u * lowOf p.ξ (I h u)) +
          a s u * lowOf p.ξ (x u)) * n s u := by
  let A : ℝ := ∑ h, w s h u * lowOf p.ξ (I h u)
  let B : ℝ := A + a s u * lowOf p.ξ (x u)
  have hA : 0 < A := by
    obtain ⟨h₀, hh₀⟩ := hpos
    exact Finset.sum_pos'
      (fun h _ => mul_nonneg (hw h) (lowOf_pos p.ξ _).le)
      ⟨h₀, Finset.mem_univ h₀, mul_pos hh₀ (lowOf_pos p.ξ _)⟩
  have hB : 0 < B :=
    add_pos_of_pos_of_nonneg hA (mul_nonneg ha (lowOf_pos p.ξ _).le)
  constructor
  · intro h
    have hold : 0 ≤ countedSum p.ξ w n I s u := (div_pos hA hn).le
    have hnew : 0 ≤ countedSum p.ξ (CountedLife.extendWeight w a) n'
        (CountedLife.extendPower I x) s u := by
      rw [CountedLife.countedSum_extendWeight]
      exact (div_pos hB hn').le
    have hs := countedSum_eq_of_lowFrom_edge_eq F p w a n n' I x hu hold hnew h
    rw [CountedLife.countedSum_extendWeight] at hs
    simp only [countedSum] at hs
    exact (div_eq_div_iff hn.ne' hn'.ne').1 hs
  · intro h
    apply lowFrom_edge_eq_of_countedSum_eq F p w a n n' I x hu
    rw [CountedLife.countedSum_extendWeight]
    simp only [countedSum]
    exact (div_eq_div_iff hn.ne' hn'.ne').2 h

/-- **Exact all-profile criterion at an edge, for an arbitrary earlier
evaluation.**  Nonnegative weights and positive divisors suffice. -/
theorem lowFrom_edge_extendWeight_forall_iff [Fintype H]
    (F : Births.Flow S) (p : Births.LongPar) (w : S → H → S → ℝ)
    (a : S → S → ℝ) (n n' : S → S → ℝ) (s u : S) (hu : F.edge u)
    (hw : ∀ h, 0 ≤ w s h u) (ha : 0 ≤ a s u)
    (hn : 0 < n s u) (hn' : 0 < n' s u) :
    (∀ (I : H → S → ℝ) (x : S → ℝ),
      lowFrom F p w n I s u =
        lowFrom F p (CountedLife.extendWeight w a) n'
          (CountedLife.extendPower I x) s u) ↔
      CompatibleAt w a n n' s u := by
  constructor
  · intro h
    by_cases hz : ∀ h, w s h u = 0
    · have ha0 : a s u = 0 := by
        by_contra hane
        have hapos : 0 < a s u := lt_of_le_of_ne ha (Ne.symm hane)
        let I : H → S → ℝ := fun _ _ => 0
        let x : S → ℝ := fun _ => 0
        have hold : 0 ≤ countedSum p.ξ w n I s u := by
          unfold countedSum
          exact div_nonneg
            (Finset.sum_nonneg fun h _ => mul_nonneg (hw h) (lowOf_pos p.ξ _).le) hn.le
        have hnew : 0 ≤ countedSum p.ξ (CountedLife.extendWeight w a) n'
            (CountedLife.extendPower I x) s u := by
          rw [CountedLife.countedSum_extendWeight]
          exact div_nonneg
            (add_nonneg
              (Finset.sum_nonneg fun h _ => mul_nonneg (hw h) (lowOf_pos p.ξ _).le)
              (mul_nonneg ha (lowOf_pos p.ξ _).le)) hn'.le
        have hs := countedSum_eq_of_lowFrom_edge_eq F p w a n n' I x hu hold hnew (h I x)
        rw [CountedLife.countedSum_extendWeight] at hs
        simp only [countedSum] at hs
        have hsum : (∑ h, w s h u * lowOf p.ξ (I h u)) = 0 := by
          apply Finset.sum_eq_zero
          intro h _
          rw [hz h, zero_mul]
        rw [hsum] at hs
        dsimp [I, x] at hs
        rw [lowOf_zero] at hs
        simp only [zero_add, mul_one, zero_div] at hs
        have : 0 < a s u / n' s u := div_pos hapos hn'
        linarith
      exact ⟨ha0, Or.inr hz⟩
    · push Not at hz
      obtain ⟨h₀, hh₀⟩ := hz
      have hhpos : 0 < w s h₀ u := lt_of_le_of_ne (hw h₀) (Ne.symm hh₀)
      have hpos : ∃ h, 0 < w s h u := ⟨h₀, hhpos⟩
      let I : H → S → ℝ := fun _ _ => 0
      have e0 := (lowFrom_edge_extendWeight_iff F p w a n n' I (fun _ => 0) s u hu hw hpos
        ha hn hn').1 (h I (fun _ => 0))
      have e1 := (lowFrom_edge_extendWeight_iff F p w a n n' I (fun _ => 1) s u hu hw hpos
        ha hn hn').1 (h I (fun _ => 1))
      dsimp [I] at e0 e1
      rw [lowOf_zero] at e0 e1
      simp only [mul_one] at e0 e1
      let A : ℝ := ∑ h, w s h u
      have hA : 0 < A := by
        dsimp [A]
        exact Finset.sum_pos' (fun h _ => hw h) ⟨h₀, Finset.mem_univ h₀, hhpos⟩
      change A * n' s u = (A + a s u) * n s u at e0
      change A * n' s u = (A + a s u * lowOf p.ξ 1) * n s u at e1
      have hl1 : lowOf p.ξ 1 < 1 := by
        simpa only [lowOf_zero] using
          ((lowOf_lt_iff (η := p.ξ) p.ξ_pos (x := 0) (y := 1)).2 zero_lt_one)
      have ha0 : a s u = 0 := by
        by_contra hane
        have hd : a s u * (1 - lowOf p.ξ 1) * n s u = 0 := by
          nlinarith [e0, e1]
        have hne1 : 1 - lowOf p.ξ 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hl1)
        exact (mul_ne_zero (mul_ne_zero hane hne1) hn.ne') hd
      have hdiv : n' s u = n s u := by
        apply mul_left_cancel₀ hA.ne'
        simpa [ha0] using e0
      exact ⟨ha0, Or.inl hdiv⟩
  · rintro ⟨ha0, hdiv | hz⟩ I x
    · apply lowFrom_edge_eq_of_countedSum_eq F p w a n n' I x hu
      rw [CountedLife.countedSum_extendWeight, countedSum, ha0, hdiv]
      simp
    · apply lowFrom_edge_eq_of_countedSum_eq F p w a n n' I x hu
      rw [CountedLife.countedSum_extendWeight]
      simp [countedSum, hz, ha0]

/-- The diagonal local condition is necessary for absent invariance. -/
theorem compatibleAt_diag_of_absent [Fintype H]
    (p : Births.LongPar) (w : S → H → S → ℝ) (a : S → S → ℝ)
    (n n' : S → S → ℝ) (newAlive : S → Prop)
    (hw : ∀ s h u, 0 ≤ w s h u) (ha : ∀ s u, 0 ≤ a s u)
    (hn : ∀ s u, 0 < n s u) (hn' : ∀ s u, 0 < n' s u)
    (h : CountedLife.AbsentInvariance p w a n n' newAlive)
    {s : S} (hs : ¬ newAlive s) : CompatibleAt w a n n' s s := by
  change a s s = 0 ∧ (n' s s = n s s ∨ ∀ h, w s h s = 0)
  apply (CountedLife.lowAt_edge_extendWeight_forall_iff
    (Births.stays (S := S)) p w a n n' s trivial
    (fun h => hw s h s) (ha s s) (hn s s) (hn' s s)).1
  intro I x
  apply h Births.stays I s x
  intro u hu
  have hus : u = s := Births.stays_reach hu
  rw [hus]
  exact hs

/-- A one-step flow makes the local condition at an off-diagonal pair
necessary for absent invariance. -/
theorem compatibleAt_of_absent [Fintype H]
    (p : Births.LongPar) (w : S → H → S → ℝ) (a : S → S → ℝ)
    (n n' : S → S → ℝ) (newAlive : S → Prop)
    (hw : ∀ s h u, 0 ≤ w s h u) (ha : ∀ s u, 0 ≤ a s u)
    (hn : ∀ s u, 0 < n s u) (hn' : ∀ s u, 0 < n' s u)
    (h : CountedLife.AbsentInvariance p w a n n' newAlive)
    {s u : S} (hs : ¬ newAlive s) (hu : ¬ newAlive u) (hsu : s ≠ u) :
    CompatibleAt w a n n' s u := by
  have hdiag : CompatibleAt w a n n' s s :=
    compatibleAt_diag_of_absent p w a n n' newAlive hw ha hn hn' h hs
  have hu_edge : (Births.oneStep hsu).edge u := by
    by_contra hu'
    exact (Ne.symm hsu)
      ((Births.oneStep_moves hsu).1 (Births.path_moves.2 ⟨hu', rfl⟩)).1
  have hreach : ∀ v, (Births.oneStep hsu).Reach s v → ¬ newAlive v := by
    intro v hv
    rcases Births.oneStep_reach hsu hv with rfl | rfl
    · exact hs
    · exact hu
  have hlow (I : H → S → ℝ) (x : S → ℝ) :
      lowFrom (Births.oneStep hsu) p w n I s u =
        lowFrom (Births.oneStep hsu) p (CountedLife.extendWeight w a) n'
          (CountedLife.extendPower I x) s u := by
    have e := h (Births.oneStep hsu) I s x hreach
    have hc := countedSum_eq_of_compatibleAt p w a n n' I x s s hdiag
    have hp : present p.ξ p.η w n I s s =
        present p.ξ p.η (CountedLife.extendWeight w a) n'
          (CountedLife.extendPower I x) s s :=
      congrArg (fun y : ℝ => y ^ (p.η / p.ξ)) hc
    change Births.longLow (Births.oneStep hsu) p (present p.ξ p.η w n I s) s =
      Births.longLow (Births.oneStep hsu) p
        (present p.ξ p.η (CountedLife.extendWeight w a) n'
          (CountedLife.extendPower I x) s) s at e
    rw [Births.oneStep_value hsu p, Births.oneStep_value hsu p, hp] at e
    have hp_u : present p.ξ p.η w n I s u =
        present p.ξ p.η (CountedLife.extendWeight w a) n'
          (CountedLife.extendPower I x) s u := by
      apply mul_left_cancel₀ (Births.step_pos p).2.ne'
      exact add_left_cancel e
    simp only [lowFrom, Births.longLow_edge hu_edge, hp_u]
  exact (lowFrom_edge_extendWeight_forall_iff (Births.oneStep hsu) p w a n n' s u
    hu_edge (fun h => hw s h u) (ha s u) (hn s u) (hn' s u)).1 hlow

/-- **Exact classification of absent-human invariance.**  For nonnegative
weights and positive divisors, all flows and all power profiles preserve the
value exactly when every ordered pair of situations where the added human is
not alive satisfies `CompatibleAt`.  In particular, when the added human is
alive nowhere, this quantifies over every pair `(s,u)`, including off-diagonal
pairs. -/
theorem absentInvariance_iff_compatibleAt [Fintype H]
    (p : Births.LongPar) (w : S → H → S → ℝ) (a : S → S → ℝ)
    (n n' : S → S → ℝ) (newAlive : S → Prop)
    (hw : ∀ s h u, 0 ≤ w s h u) (ha : ∀ s u, 0 ≤ a s u)
    (hn : ∀ s u, 0 < n s u) (hn' : ∀ s u, 0 < n' s u) :
    CountedLife.AbsentInvariance p w a n n' newAlive ↔
      ∀ s u, ¬ newAlive s → ¬ newAlive u → CompatibleAt w a n n' s u := by
  constructor
  · intro h s u hs hu
    by_cases hsu : s = u
    · subst u
      exact compatibleAt_diag_of_absent p w a n n' newAlive hw ha hn hn' h hs
    · exact compatibleAt_of_absent p w a n n' newAlive hw ha hn hn' h hs hu hsu
  · intro h F I s x hl
    apply CountedLife.lowAt_extendWeight_of_countedSum_eq_on_reach F p w a n n' I x s
    intro u hu
    apply countedSum_eq_of_compatibleAt
    exact h s u (hl s .refl) (hl u hu)

/-- With positive old weights and zero added weight, absent invariance is
exactly divisor agreement at every relevant ordered pair. -/
theorem absentInvariance_zeroWeight_pos_iff_divisor_eq [Fintype H] [Nonempty H]
    (p : Births.LongPar) (w : S → H → S → ℝ) (n n' : S → S → ℝ)
    (newAlive : S → Prop) (hw : ∀ s h u, 0 < w s h u)
    (hn : ∀ s u, 0 < n s u) (hn' : ∀ s u, 0 < n' s u) :
    CountedLife.AbsentInvariance p w (fun _ _ => 0) n n' newAlive ↔
      ∀ s u, ¬ newAlive s → ¬ newAlive u → n' s u = n s u := by
  have hw0 : ∀ s h u, 0 ≤ w s h u := fun s h u => (hw s h u).le
  have ha0 : ∀ (s u : S), 0 ≤ (0 : ℝ) := fun _ _ => le_rfl
  constructor
  · intro h s u hs hu
    have hc := (absentInvariance_iff_compatibleAt p w (fun _ _ => 0) n n' newAlive
      hw0 ha0 hn hn').1 h s u hs hu
    rcases hc with ⟨-, hdiv | hz⟩
    · exact hdiv
    · let h₀ : H := Classical.choice (inferInstance : Nonempty H)
      exact False.elim ((ne_of_gt (hw s h₀ u)) (hz h₀))
  · intro h
    apply (absentInvariance_iff_compatibleAt p w (fun _ _ => 0) n n' newAlive
      hw0 ha0 hn hn').2
    intro s u hs hu
    exact ⟨rfl, Or.inl (h s u hs hu)⟩

/-- A situation-only factor is not invisible merely because it is positive:
for positive old weights and an added human alive nowhere, absent invariance
forces that factor to be one at every situation. -/
theorem absentInvariance_zeroWeight_situationOnly_iff [Fintype H] [Nonempty H] [Nonempty S]
    (p : Births.LongPar) (w : S → H → S → ℝ) (d : S → ℝ)
    (hw : ∀ s h u, 0 < w s h u) (hd : ∀ u, 0 < d u) :
    CountedLife.AbsentInvariance p w (fun _ _ => 0) (fun _ _ => 1)
      (fun _ u => d u) (fun _ => False) ↔ ∀ u, d u = 1 := by
  rw [absentInvariance_zeroWeight_pos_iff_divisor_eq p w (fun _ _ => 1)
    (fun _ u => d u) (fun _ => False) hw (fun _ _ => one_pos) (fun s u => hd u)]
  constructor
  · intro h u
    let s : S := Classical.choice (inferInstance : Nonempty S)
    have e := h s u (by simp) (by simp)
    simpa using e
  · intro h s u _ _
    simp [h u]

/-- The absent-local condition also suffices for dead invariance; the past
alive premise of the dead axiom is simply not needed. -/
theorem deadInvariance_of_compatibleAt [Fintype H]
    (p : Births.LongPar) (w : S → H → S → ℝ) (a : S → S → ℝ)
    (n n' : S → S → ℝ) (newAlive : S → Prop)
    (hw : ∀ s h u, 0 ≤ w s h u) (ha : ∀ s u, 0 ≤ a s u)
    (hn : ∀ s u, 0 < n s u) (hn' : ∀ s u, 0 < n' s u)
    (h : ∀ s u, ¬ newAlive s → ¬ newAlive u → CompatibleAt w a n n' s u) :
    CountedLife.DeadInvariance p w a n n' newAlive := by
  have ha' : CountedLife.AbsentInvariance p w a n n' newAlive :=
    (absentInvariance_iff_compatibleAt p w a n n' newAlive hw ha hn hn').2 h
  intro F I s x _ hd
  exact ha' F I s x hd

/-- **Sharp sufficient condition for unborn invariance.**  Whenever the
added human is not alive at the evaluation, the local condition must hold at
all summed situations, including situations where the human is alive. -/
theorem unbornInvariance_of_compatibleAt [Fintype H]
    (p : Births.LongPar) (w : S → H → S → ℝ) (a : S → S → ℝ)
    (n n' : S → S → ℝ) (newAlive : S → Prop)
    (h : ∀ s u, ¬ newAlive s → CompatibleAt w a n n' s u) :
    CountedLife.UnbornInvariance p w a n n' newAlive := by
  intro F I s x hs _
  apply CountedLife.lowAt_extendWeight_of_countedSum_eq_on_reach F p w a n n' I x s
  intro u hu
  exact countedSum_eq_of_compatibleAt p w a n n' I x s u (h s u hs)

/-- **One numerical obstruction for all three life verdicts.**  The old weight
is positive and evaluation-independent, the added weight is zero, and the two
divisors agree except at the reachable pair `(.now, .left)`.  Nevertheless the
values at `.now` differ. -/
theorem fork_zeroWeight_value_ne :
    lowAt Births.fork onePar unitWeight (fun _ _ => (1 : ℝ)) (fun _ _ => 0) .now ≠
      lowAt Births.fork onePar
        (CountedLife.extendWeight unitWeight (fun _ _ => 0)) forkDivisor
        (CountedLife.extendPower (fun _ _ => 0) (fun _ => 0)) .now := by
  intro e
  unfold lowAt lowFrom at e
  rw [Births.fork_now, Births.fork_now] at e
  norm_num [present, countedSum, unitWeight, forkDivisor, onePar,
    lowOf_zero, CountedLife.extendWeight, CountedLife.extendPower,
    Fintype.sum_option] at e
  nlinarith [expFactor_pos (1 : ℝ) 1]

end SafeAgents.CountedLife.DivisorClassification

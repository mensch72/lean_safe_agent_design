import Trial.Power.BirthsTime
import Trial.Rules.HierBirths

/-!
# Long-term power with situation-dependent effective weights

This file generalises the over-time construction in `BirthsTime` from a Boolean
counting rule to the effective weights and divisor of `OpenHier.countedLow`.
The discount recursion is unchanged.  The main theorem characterises
evaluation-independence of the whole long-term family: for positive weights and
divisors it holds exactly when every normalized coefficient `w s h u / n s u`
is independent of the evaluation `s`.
-/

namespace SafeAgents.CountedTime

open WholeLow Births

variable {S H : Type}

/-- The effective coefficient of player `h`, before multiplying by powerlessness. -/
noncomputable def normalized (w : S → H → S → ℝ) (n : S → S → ℝ) (s : S) (h : H) (u : S) : ℝ :=
  w s h u / n s u

/-- The counted sum of powerlessness, with a situation-dependent divisor. -/
noncomputable def countedSum [Fintype H] (ξ : ℝ) (w : S → H → S → ℝ) (n : S → S → ℝ)
    (I : H → S → ℝ) (s u : S) : ℝ :=
  (∑ h, w s h u * lowOf ξ (I h u)) / n s u

/-- The present lack of power, exactly the formula used by `OpenHier.countedLow`. -/
noncomputable def present [Fintype H] (ξ η : ℝ) (w : S → H → S → ℝ) (n : S → S → ℝ)
    (I : H → S → ℝ) (s u : S) : ℝ :=
  countedSum ξ w n I s u ^ (η / ξ)

/-- Long-term powerlessness at `u`, using the counting rule of the evaluation `s`. -/
noncomputable def lowFrom [Fintype H] (F : Flow S) (p : LongPar)
    (w : S → H → S → ℝ) (n : S → S → ℝ) (I : H → S → ℝ) (s u : S) : ℝ :=
  longLow F p (present p.ξ p.η w n I s) u

/-- Long-term powerlessness evaluated at the same situation. -/
noncomputable def lowAt [Fintype H] (F : Flow S) (p : LongPar)
    (w : S → H → S → ℝ) (n : S → S → ℝ) (I : H → S → ℝ) (s : S) : ℝ :=
  lowFrom F p w n I s s

/-- The divisor can be moved inside the sum, giving the normalized coefficients. -/
theorem countedSum_eq_sum_normalized [Fintype H] (ξ : ℝ) (w : S → H → S → ℝ)
    (n : S → S → ℝ) (I : H → S → ℝ) (s u : S) :
    countedSum ξ w n I s u = ∑ h, normalized w n s h u * lowOf ξ (I h u) := by
  rw [countedSum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro h _
  dsimp [normalized]
  ring

/-- Positive effective weights and divisor make the counted sum positive. -/
theorem countedSum_pos [Fintype H] [Nonempty H] {ξ : ℝ} {w : S → H → S → ℝ}
    {n : S → S → ℝ} (hw : ∀ s h u, 0 < w s h u) (hn : ∀ s u, 0 < n s u)
    (I : H → S → ℝ) (s u : S) : 0 < countedSum ξ w n I s u := by
  unfold countedSum
  exact div_pos
    (Finset.sum_pos (fun h _ => mul_pos (hw s h u) (lowOf_pos _ _)) Finset.univ_nonempty)
    (hn s u)

/-- On positive counted sums, equality of present lacks is equality of the sums. -/
theorem present_eq_iff_countedSum_eq [Fintype H] [Nonempty H] {ξ η : ℝ}
    {w : S → H → S → ℝ} {n : S → S → ℝ}
    (hw : ∀ s h u, 0 < w s h u) (hn : ∀ s u, 0 < n s u)
    (hξ : ξ ≠ 0) (hη : η ≠ 0) (I : H → S → ℝ) (s s' u : S) :
    present ξ η w n I s u = present ξ η w n I s' u ↔
      countedSum ξ w n I s u = countedSum ξ w n I s' u := by
  exact Real.rpow_left_inj (countedSum_pos hw hn I s u).le
    (countedSum_pos hw hn I s' u).le (div_ne_zero hη hξ)

/-- The edge equation of the counted long-term recursion. -/
theorem lowFrom_edge [Fintype H] (F : Flow S) (p : LongPar)
    (w : S → H → S → ℝ) (n : S → S → ℝ) (I : H → S → ℝ) {s u : S} (hu : F.edge u) :
    lowFrom F p w n I s u = p.κ * present p.ξ p.η w n I s u := by
  exact longLow_edge hu

/-- The discounted move equation of the counted long-term recursion. -/
theorem lowFrom_step [Fintype H] (F : Flow S) (p : LongPar)
    (w : S → H → S → ℝ) (n : S → S → ℝ) (I : H → S → ℝ) {s u : S} (hu : ¬ F.edge u) :
    lowFrom F p w n I s u = Meas.expect (F.next u) fun m =>
      p.κ * (1 - expFactor p.r m.1) * present p.ξ p.η w n I s u +
        expFactor p.r m.1 * lowFrom F p w n I s m.2 := by
  exact longLow_step hu

/-- On the edge-only flow, long-term powerlessness is just the present lack. -/
theorem lowFrom_stays [Fintype H] (p : LongPar) (w : S → H → S → ℝ)
    (n : S → S → ℝ) (I : H → S → ℝ) (s u : S) :
    lowFrom (stays) p w n I s u = p.κ * present p.ξ p.η w n I s u := by
  exact lowFrom_edge (stays) p w n I trivial

/-- Two positive linear forms that agree on every positive vector have the same
coefficients.  The proof compares the all-one vector with the vector that is two
in one coordinate. -/
theorem eq_of_forall_pos_sum_mul_eq [Fintype H] {a b : H → ℝ}
    (h : ∀ x : H → ℝ, (∀ i, 0 < x i) → (∑ i, a i * x i) = ∑ i, b i * x i)
    (i : H) : a i = b i := by
  classical
  let x₀ : H → ℝ := fun _ => 1
  let x₁ : H → ℝ := fun j => if j = i then 2 else 1
  have hx₀ : ∀ j, 0 < x₀ j := by
    intro j
    dsimp [x₀]
    norm_num
  have hx₁ : ∀ j, 0 < x₁ j := by
    intro j
    dsimp [x₁]
    split_ifs <;> norm_num
  have h₀ := h x₀ hx₀
  have h₁ := h x₁ hx₁
  have hd : (∑ j, (a j - b j) * (x₁ j - x₀ j)) = 0 := by
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]
    linear_combination h₁ - h₀
  have hx : ∀ j, x₁ j - x₀ j = if j = i then 1 else 0 := by
    intro j
    dsimp [x₁, x₀]
    split_ifs <;> norm_num
  simp_rw [hx] at hd
  have hi : a i - b i = 0 := by
    simpa using hd
  exact sub_eq_zero.1 hi

/-- **Characterisation of evaluation-independence over time.**  For positive
weights and divisors, the whole discounted long-term family is independent of
the evaluation situation exactly when all normalized effective coefficients are
independent of it.  Necessity uses the edge-only flow and arbitrary power
profiles; sufficiency uses the defining recursion for every flow. -/
theorem lowFrom_evalIndependent_iff_normalized [Fintype H] [Nonempty H]
    (p : LongPar) (w : S → H → S → ℝ) (n : S → S → ℝ)
    (hw : ∀ s h u, 0 < w s h u) (hn : ∀ s u, 0 < n s u) :
    (∀ (F : Flow S) (I : H → S → ℝ) (s s' u : S),
      lowFrom F p w n I s u = lowFrom F p w n I s' u) ↔
    ∀ s s' u h, normalized w n s h u = normalized w n s' h u := by
  constructor
  · intro h s s' u i
    have hPresent : ∀ (I : H → S → ℝ) (s s' u : S),
        present p.ξ p.η w n I s u = present p.ξ p.η w n I s' u := by
      intro I s s' u
      have e := h (stays) I s s' u
      rw [lowFrom_stays, lowFrom_stays] at e
      exact mul_left_cancel₀ p.κ_pos.ne' e
    have hSum : ∀ (I : H → S → ℝ) (s s' u : S),
        countedSum p.ξ w n I s u = countedSum p.ξ w n I s' u := by
      intro I s s' u
      exact (present_eq_iff_countedSum_eq hw hn p.ξ_pos.ne' p.η_pos.ne' I s s' u).1
        (hPresent I s s' u)
    apply eq_of_forall_pos_sum_mul_eq (a := fun h => normalized w n s h u)
      (b := fun h => normalized w n s' h u) ?_ i
    intro x hx
    let I : H → S → ℝ := fun h _ => levelL p.ξ (x h)
    have e := hSum I s s' u
    rw [countedSum_eq_sum_normalized, countedSum_eq_sum_normalized] at e
    have hlow (h : H) : lowOf p.ξ (I h u) = x h := by
      dsimp [I]
      exact lowOf_levelL p.ξ_pos.ne' (hx h)
    simp_rw [hlow] at e
    exact e
  · intro hc F I s s' u
    have hp : present p.ξ p.η w n I s = present p.ξ p.η w n I s' := by
      funext v
      unfold present
      have hs : countedSum p.ξ w n I s v = countedSum p.ξ w n I s' v := by
        rw [countedSum_eq_sum_normalized, countedSum_eq_sum_normalized]
        apply Finset.sum_congr rfl
        intro h _
        rw [hc s s' v h]
      rw [hs]
    simp only [lowFrom, hp]

/-- **Cut where the values for the evaluation's counted set are given.**  This
is `Births.AxiomCutSet` for arbitrary effective weights and divisors. -/
def CutSet [Fintype H] (p : LongPar) (w : S → H → S → ℝ) (n : S → S → ℝ) : Prop :=
  ∀ (F : Flow S) (I I' : H → S → ℝ) (s : S), ¬ F.edge s →
    countedSum p.ξ w n I s s = countedSum p.ξ w n I' s s →
    (∀ u, F.Moves s u → lowFrom F p w n I s u = lowFrom F p w n I' s u) →
    lowAt F p w n I s = lowAt F p w n I' s

/-- **Cut where the version's own values are given.** -/
def CutOwn [Fintype H] (p : LongPar) (w : S → H → S → ℝ) (n : S → S → ℝ) : Prop :=
  ∀ (F : Flow S) (I I' : H → S → ℝ) (s : S), ¬ F.edge s →
    countedSum p.ξ w n I s s = countedSum p.ξ w n I' s s →
    (∀ u, F.Moves s u → lowAt F p w n I u = lowAt F p w n I' u) →
    lowAt F p w n I s = lowAt F p w n I' s

/-- **Earlier and later evaluations give the same order of two next situations.** -/
def SameOrder [Fintype H] (p : LongPar) (w : S → H → S → ℝ) (n : S → S → ℝ) : Prop :=
  ∀ (F : Flow S) (I : H → S → ℝ) (s s' : S), F.Reach s s' →
    ∀ u v, F.Moves s' u → F.Moves s' v →
      (lowFrom F p w n I s u ≤ lowFrom F p w n I s v ↔
        lowFrom F p w n I s' u ≤ lowFrom F p w n I s' v)

/-- Every effective counting rule satisfies the counted-set cut axiom. -/
theorem cutSet [Fintype H] (p : LongPar) (w : S → H → S → ℝ) (n : S → S → ℝ) :
    CutSet p w n := by
  unfold CutSet
  intro F I I' s hs hcount hnext
  change longLow F p (present p.ξ p.η w n I s) s =
    longLow F p (present p.ξ p.η w n I' s) s
  rw [longLow_step hs, longLow_step hs]
  refine Meas.expect_congr fun a ha => ?_
  have h1 := hnext a.2 ⟨hs, a.1, ha⟩
  change longLow F p (present p.ξ p.η w n I s) a.2 =
    longLow F p (present p.ξ p.η w n I' s) a.2 at h1
  have hp : present p.ξ p.η w n I s s = present p.ξ p.η w n I' s s :=
    congrArg (fun x : ℝ => x ^ (p.η / p.ξ)) hcount
  rw [h1, hp]

/-- Evaluation-independence gives both the own-values cut axiom and the axiom
that earlier and later evaluations rank alike. -/
theorem cutOwn_and_sameOrder_of_evalIndependent [Fintype H] (p : LongPar)
    (w : S → H → S → ℝ) (n : S → S → ℝ)
    (h : ∀ (F : Flow S) (I : H → S → ℝ) (s s' u : S),
      lowFrom F p w n I s u = lowFrom F p w n I s' u) :
    CutOwn p w n ∧ SameOrder p w n := by
  constructor
  · unfold CutOwn
    intro F I I' s hs hcount hnext
    have hc := cutSet p w n
    unfold CutSet at hc
    apply hc F I I' s hs hcount
    intro u hu
    calc
      lowFrom F p w n I s u = lowFrom F p w n I u u := h F I s u u
      _ = lowAt F p w n I u := rfl
      _ = lowAt F p w n I' u := hnext u hu
      _ = lowFrom F p w n I' u u := rfl
      _ = lowFrom F p w n I' s u := (h F I' s u u).symm
  · unfold SameOrder
    intro F I s s' _ u v _ _
    rw [h F I s s' u, h F I s s' v]

/-- The normalized-coefficient condition is sufficient for the own-values cut
and common-order axioms. -/
theorem cutOwn_and_sameOrder_of_normalized [Fintype H] [Nonempty H]
    (p : LongPar) (w : S → H → S → ℝ) (n : S → S → ℝ)
    (hw : ∀ s h u, 0 < w s h u) (hn : ∀ s u, 0 < n s u)
    (hc : ∀ s s' u h, normalized w n s h u = normalized w n s' h u) :
    CutOwn p w n ∧ SameOrder p w n :=
  cutOwn_and_sameOrder_of_evalIndependent p w n
    ((lowFrom_evalIndependent_iff_normalized p w n hw hn).2 hc)

/-! ### Bridge to `OpenHier.countedLow` -/

variable {A Ar ι : Type} {St : ι → Type}

/-- The present lack defined here is definitionally `OpenHier.countedLow` when
the power profile is the hierarchy's `levelI` of `V`. -/
theorem present_eq_countedLow [Fintype H] (N : OpenHier H A Ar ι St)
    (w : Sit ι St → H → Sit ι St → ℝ) (n : Sit ι St → Sit ι St → ℝ)
    (ρ : Sit ι St → Ar → ℝ) (s u : Sit ι St) :
    present N.par.ξ N.par.η w n (fun h u => levelI N.par.ζ (N.V ρ h u)) s u =
      N.countedLow w n ρ s u := by
  rfl

end SafeAgents.CountedTime

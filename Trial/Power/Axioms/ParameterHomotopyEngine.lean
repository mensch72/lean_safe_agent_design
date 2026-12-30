import Trial.Power.Axioms.TwoRatesStockOwnCompletedConnected

/-!
# Projection and closedness engine for completed monotone graphs

The completed graph fills the vertical fibre between the two one-sided limits.
These results concern that completed graph itself: filled points at a jump are
not asserted to be fixed points of any particular fixed-point equation.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.ParameterHomotopyEngine

open SafeAgents.StockChain.OwnFixedPoint.ConnectedCompletedGraph
open SafeAgents.StockChain.OwnFixedPoint.M9FilledGraph
open Filter Set
open scoped Topology

section Univ

variable {L : ℝ → ℝ}

/-- The ordinary graph of a monotone function lies in its completed graph. -/
theorem self_mem_completedGraphOn_univ (hL : Monotone L) (x : ℝ) :
    (x, L x) ∈ completedGraphOn L univ := by
  exact ⟨mem_univ x, leftLimitOn_univ_le hL x, le_rightLimitOn_univ hL x⟩

/-- The completed graph of a monotone function on `ℝ` is closed. -/
theorem isClosed_completedGraphOn_univ (hL : Monotone L) :
    IsClosed (completedGraphOn L univ) := by
  rw [← closure_eq_iff_isClosed]
  apply Set.Subset.antisymm
  · intro p hp
    rcases mem_closure_iff_seq_limit.mp hp with ⟨q, hq, hqt⟩
    have hx : Tendsto (fun n => (q n).1) atTop (𝓝 p.1) := by
      simpa only [Function.comp_def] using
        (continuous_fst.tendsto p).comp hqt
    have hy : Tendsto (fun n => (q n).2) atTop (𝓝 p.2) := by
      simpa only [Function.comp_def] using
        (continuous_snd.tendsto p).comp hqt
    refine ⟨mem_univ p.1, ?_, ?_⟩
    · rw [leftLimitOn_univ]
      refine csSup_le ((nonempty_Iio (a := p.1)).image L) ?_
      rintro z ⟨t, ht, rfl⟩
      have hev : ∀ᶠ n in atTop, t < (q n).1 :=
        hx.eventually (Ioi_mem_nhds ht)
      have hev2 : ∀ᶠ n in atTop, L t ≤ (q n).2 := by
        filter_upwards [hev] with n hn
        apply le_trans ?_ (hq n).2.1
        rw [leftLimitOn_univ]
        exact le_csSup (hL.map_bddAbove bddAbove_Iio) ⟨t, hn, rfl⟩
      exact ge_of_tendsto hy hev2
    · rw [rightLimitOn_univ]
      refine le_csInf ((nonempty_Ioi (a := p.1)).image L) ?_
      rintro z ⟨t, ht, rfl⟩
      have hev : ∀ᶠ n in atTop, (q n).1 < t :=
        hx.eventually (Iio_mem_nhds ht)
      have hev2 : ∀ᶠ n in atTop, (q n).2 ≤ L t := by
        filter_upwards [hev] with n hn
        apply le_trans (hq n).2.2
        rw [rightLimitOn_univ]
        exact csInf_le (hL.map_bddBelow bddBelow_Ioi) ⟨t, hn, rfl⟩
      exact le_of_tendsto hy hev2
  · exact subset_closure

/-- The parameter projection of a completed monotone graph on `ℝ` is all of `ℝ`. -/
theorem fst_completedGraphOn_univ (hL : Monotone L) :
    Prod.fst '' completedGraphOn L univ = univ := by
  apply eq_univ_of_forall
  intro x
  exact ⟨(x, L x), self_mem_completedGraphOn_univ hL x, rfl⟩

/-- A completed monotone graph on `ℝ` is one connected component, based at any
point of its ordinary graph. -/
theorem connectedComponentIn_completedGraphOn_univ (hL : Monotone L) (x : ℝ) :
    connectedComponentIn (completedGraphOn L univ) (x, L x) =
      completedGraphOn L univ := by
  exact (isConnected_completedGraphOn_univ hL).2.connectedComponentIn
    (self_mem_completedGraphOn_univ hL x)

/-- The connected component through `(x, L x)` projects onto the whole
parameter line. -/
theorem fst_connectedComponentIn_completedGraphOn_univ (hL : Monotone L) (x : ℝ) :
    Prod.fst '' connectedComponentIn (completedGraphOn L univ) (x, L x) = univ := by
  rw [connectedComponentIn_completedGraphOn_univ hL x,
    fst_completedGraphOn_univ hL]

end Univ

section Nonnegative

variable {L : ℝ → ℝ}

/-- At zero, a monotone-on-`Ici 0` function value lies below its relative right
limit. -/
theorem self_le_rightLimitOn_Ici_zero (hL : MonotoneOn L (Ici 0)) :
    L 0 ≤ rightLimitOn L (Ici 0) 0 := by
  rw [rightLimitOn_Ici_zero]
  refine le_csInf ((nonempty_Ioi (a := (0 : ℝ))).image L) ?_
  rintro z ⟨t, ht, rfl⟩
  exact hL (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht.le) ht.le

/-- The ordinary graph over `Ici 0` lies in the relative completed graph when
`L 0` is nonnegative (the relative left limit at the endpoint is zero). -/
theorem self_mem_completedGraphOn_Ici (hL : MonotoneOn L (Ici 0)) (hL0 : 0 ≤ L 0)
    {x : ℝ} (hx : x ∈ Ici 0) : (x, L x) ∈ completedGraphOn L (Ici 0) := by
  refine ⟨hx, ?_, ?_⟩
  · by_cases hx0 : x = 0
    · subst x
      rw [leftLimitOn_Ici_zero]
      exact hL0
    · exact leftLimitOn_Ici_le_self hL (lt_of_le_of_ne hx (Ne.symm hx0))
  · by_cases hx0 : x = 0
    · subst x
      exact self_le_rightLimitOn_Ici_zero hL
    · exact self_le_rightLimitOn_Ici hL (lt_of_le_of_ne hx (Ne.symm hx0))

/-- The parameter projection of a relative completed monotone graph is exactly
its nonnegative parameter domain. -/
theorem fst_completedGraphOn_Ici (hL : MonotoneOn L (Ici 0)) (hL0 : 0 ≤ L 0) :
    Prod.fst '' completedGraphOn L (Ici 0) = Ici 0 := by
  apply Set.Subset.antisymm
  · rintro x ⟨p, hp, rfl⟩
    exact hp.1
  · intro x hx
    exact ⟨(x, L x), self_mem_completedGraphOn_Ici hL hL0 hx, rfl⟩

/-- The endpoint hypothesis in `fst_completedGraphOn_Ici` cannot be dropped:
for the constant function `-1`, the relative completed fibre at zero is empty. -/
theorem zero_not_mem_fst_completedGraphOn_Ici_constant_neg :
    (0 : ℝ) ∉ Prod.fst ''
      completedGraphOn (fun _ : ℝ => (-1 : ℝ)) (Ici 0) := by
  rintro ⟨p, hp, hp0⟩
  have hp1 : p.1 = 0 := hp0
  have hleft := hp.2.1
  have hright := hp.2.2
  rw [hp1, leftLimitOn_Ici_zero] at hleft
  have hr : rightLimitOn (fun _ : ℝ => (-1 : ℝ)) (Ici 0) 0 = -1 := by
    rw [rightLimitOn_Ici_zero]
    simp
  rw [hp1, hr] at hright
  linarith

/-- On `Ici 0`, the completed graph is the connected component through any
point of its ordinary graph. -/
theorem connectedComponentIn_completedGraphOn_Ici
    (hL : MonotoneOn L (Ici 0)) (hL0 : 0 ≤ L 0)
    {x : ℝ} (hx : x ∈ Ici 0) :
    connectedComponentIn (completedGraphOn L (Ici 0)) (x, L x) =
      completedGraphOn L (Ici 0) := by
  exact (isConnected_completedGraphOn_Ici_of_monotoneOn hL hL0).2.connectedComponentIn
    (self_mem_completedGraphOn_Ici hL hL0 hx)

/-- The connected component through an ordinary graph point projects onto the
whole nonnegative parameter range. -/
theorem fst_connectedComponentIn_completedGraphOn_Ici
    (hL : MonotoneOn L (Ici 0)) (hL0 : 0 ≤ L 0)
    {x : ℝ} (hx : x ∈ Ici 0) :
    Prod.fst '' connectedComponentIn (completedGraphOn L (Ici 0)) (x, L x) = Ici 0 := by
  rw [connectedComponentIn_completedGraphOn_Ici hL hL0 hx,
    fst_completedGraphOn_Ici hL hL0]

end Nonnegative

end SafeAgents.StockChain.OwnFixedPoint.ParameterHomotopyEngine

import Trial.Power.Axioms.TwoRatesStockOwnFilledGraph
import Trial.Power.Axioms.TwoRatesStockOwnJumps

/-!
# Limit points of the graph and of the fixed-point set at the saddle node

We first record two general facts about a nondecreasing function `L : ℝ → ℝ`:
the closure of its graph lies in the completed graph, and at a strict jump an
interior vertical point which is not the graph value lies in the completed graph
but not in the closure of the graph.

For the explicit saddle-node parameters of the two-rates stock model we then
compute the complete one-sided behaviour of the least branch at the critical
strength `β₀ = 2 log 2`: the left limit is `25/34`, the right limit is the
separate high root `225/289` (not `3/4`), the completed vertical section is
exactly `[25/34, 225/289]`, and the fixed-point set at `β₀` consists only of
the two endpoints. Consequently every interior point of the completed section,
including `(β₀, 3/4)`, is in the completed graph but is neither a fixed point
nor a limit point of fixed points; indeed it is not even a limit point of the
graph. Above `β₀` the least fixed point is at least `225/289`.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.CompletedLimitPoints

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.Order
open SafeAgents.StockChain.OwnFixedPoint.BetaStatics
open SafeAgents.StockChain.OwnFixedPoint.BetaContinuity
open SafeAgents.StockChain.OwnFixedPoint.SaddleNode
open SafeAgents.StockChain.OwnFixedPoint.Jumps
open SafeAgents.StockChain.OwnFixedPoint.M9FilledGraph
open Filter Set
open scoped Topology

/-! ## General monotone graph limits lie in the completed graph -/

/-- Every limit point of the graph of a nondecreasing function belongs to its
completed graph on `univ`. -/
theorem closure_graph_subset_completedGraphOn_univ {L : ℝ → ℝ} (hL : Monotone L) :
    closure {p : ℝ × ℝ | p.2 = L p.1} ⊆ completedGraphOn L univ := by
  intro p hp
  rcases mem_closure_iff_seq_limit.mp hp with ⟨q, hq, hqt⟩
  have hx : Tendsto (fun n => (q n).1) atTop (𝓝 p.1) := by
    simpa [Function.comp_def] using
      ((continuous_fst (X := ℝ) (Y := ℝ)).tendsto p).comp hqt
  have hy : Tendsto (fun n => (q n).2) atTop (𝓝 p.2) := by
    simpa [Function.comp_def] using
      ((continuous_snd (X := ℝ) (Y := ℝ)).tendsto p).comp hqt
  refine ⟨mem_univ p.1, ?_, ?_⟩
  · unfold leftLimitOn
    rw [univ_inter]
    refine csSup_le ⟨L (p.1 - 1), ⟨p.1 - 1, show p.1 - 1 < p.1 by linarith, rfl⟩⟩ ?_
    rintro z ⟨t, ht, rfl⟩
    have hev : ∀ᶠ n in atTop, t < (q n).1 :=
      hx.eventually (Ioi_mem_nhds ht)
    have hev2 : ∀ᶠ n in atTop, L t ≤ (q n).2 := by
      filter_upwards [hev] with n hn
      rw [hq n]
      exact hL hn.le
    exact ge_of_tendsto hy hev2
  · unfold rightLimitOn
    rw [univ_inter]
    refine le_csInf ⟨L (p.1 + 1), ⟨p.1 + 1, show p.1 < p.1 + 1 by linarith, rfl⟩⟩ ?_
    rintro z ⟨t, ht, rfl⟩
    have hev : ∀ᶠ n in atTop, (q n).1 < t :=
      hx.eventually (Iio_mem_nhds ht)
    have hev2 : ∀ᶠ n in atTop, (q n).2 ≤ L t := by
      filter_upwards [hev] with n hn
      rw [hq n]
      exact hL hn.le
    exact le_of_tendsto hy hev2


/-- At a strict jump of a nondecreasing function, every interior vertical point
that is not the graph value belongs to the completed graph but is not a limit
point of the graph. -/
theorem completedGraphOn_univ_not_mem_closure_graph_of_jump {L : ℝ → ℝ} (hL : Monotone L)
    {x y : ℝ} (hleft : leftLimitOn L univ x < y) (hy : y < rightLimitOn L univ x)
    (hne : y ≠ L x) :
    (x, y) ∈ completedGraphOn L univ ∧
      (x, y) ∉ closure {p : ℝ × ℝ | p.2 = L p.1} := by
  constructor
  · exact ⟨mem_univ x, hleft.le, hy.le⟩
  · intro hcl
    rcases mem_closure_iff_seq_limit.mp hcl with ⟨q, hq, hqt⟩
    have hx : Tendsto (fun n => (q n).1) atTop (𝓝 x) := by
      simpa [Function.comp_def] using
        ((continuous_fst (X := ℝ) (Y := ℝ)).tendsto (x, y)).comp hqt
    have hyq : Tendsto (fun n => (q n).2) atTop (𝓝 y) := by
      simpa [Function.comp_def] using
        ((continuous_snd (X := ℝ) (Y := ℝ)).tendsto (x, y)).comp hqt
    have hbddAbove : BddAbove (L '' Iio x) :=
      ⟨L x, by rintro z ⟨t, ht, rfl⟩; exact hL ht.le⟩
    have hbddBelow : BddBelow (L '' Ioi x) :=
      ⟨L x, by rintro z ⟨t, ht, rfl⟩; exact hL ht.le⟩
    have hleftEq : leftLimitOn L univ x = sSup (L '' Iio x) := by
      unfold leftLimitOn
      rw [univ_inter]
    have hrightEq : rightLimitOn L univ x = sInf (L '' Ioi x) := by
      unfold rightLimitOn
      rw [univ_inter]
    have hcases : (∃ᶠ n in atTop, (q n).1 < x) ∨ (∃ᶠ n in atTop, (q n).1 = x) ∨
        (∃ᶠ n in atTop, x < (q n).1) := by
      by_contra h
      have hA : ¬ (∃ᶠ n in atTop, (q n).1 < x) := fun hA => h (Or.inl hA)
      have hB : ¬ (∃ᶠ n in atTop, (q n).1 = x) :=
        fun hB => h (Or.inr (Or.inl hB))
      have hC : ¬ (∃ᶠ n in atTop, x < (q n).1) :=
        fun hC => h (Or.inr (Or.inr hC))
      have eA := not_frequently.mp hA
      have eB := not_frequently.mp hB
      have eC := not_frequently.mp hC
      have hfalse : ∀ᶠ n : ℕ in atTop, False := by
        filter_upwards [eA, eB, eC] with n hnA hnB hnC
        have hge : x ≤ (q n).1 := le_of_not_gt hnA
        have hle : (q n).1 ≤ x := le_of_not_gt hnC
        exact hnB (le_antisymm hle hge)
      rcases hfalse.exists with ⟨n, hn⟩
      exact hn
    rcases hcases with hf | hf | hf
    · have hfreq : ∃ᶠ n in atTop, (q n).2 ≤ leftLimitOn L univ x := by
        refine hf.mono ?_
        intro n hn
        rw [hq n, hleftEq]
        exact le_csSup hbddAbove ⟨(q n).1, hn, rfl⟩
      exact (not_le_of_gt hleft) (le_of_tendsto_of_frequently hyq hfreq)
    · have hfreq_le : ∃ᶠ n in atTop, (q n).2 ≤ L x := by
        refine hf.mono ?_
        intro n hn
        rw [hq n, hn]
      have hfreq_ge : ∃ᶠ n in atTop, L x ≤ (q n).2 := by
        refine hf.mono ?_
        intro n hn
        rw [hq n, hn]
      have hle : y ≤ L x := le_of_tendsto_of_frequently hyq hfreq_le
      have hge : L x ≤ y := ge_of_tendsto_of_frequently hyq hfreq_ge
      exact hne (le_antisymm hle hge)
    · have hfreq : ∃ᶠ n in atTop, rightLimitOn L univ x ≤ (q n).2 := by
        refine hf.mono ?_
        intro n hn
        rw [hq n, hrightEq]
        exact csInf_le hbddBelow ⟨(q n).1, hn, rfl⟩
      exact (not_le_of_gt hy) (ge_of_tendsto_of_frequently hyq hfreq)


/-! ## The exact saddle-node completed vertical section -/

/-- The least own-reference branch at the explicit saddle-node parameters. -/
noncomputable abbrev saddleL (β : ℝ) : ℝ :=
  stockOwnLeast saddleGammaH 1 (17 / 10) saddleTheta β

/-- At the saddle-node strength, the only fixed points are the double root
`25 / 34` and the separate high root `225 / 289`. -/
theorem saddle_fixedPoint_iff_critical (x : ℝ) :
    stockOwnFixedPoint saddleGammaH 1 (17 / 10) saddleTheta saddleBeta x ↔
      x = 25 / 34 ∨ x = 225 / 289 := by
  constructor
  · intro hx
    have hb := stockOwnFixedPoint_bounds hx
    have hhalf : (1 / 2 : ℝ) < x := saddle_fixed_gt_half saddle_beta_pos hx
    have hm : stockHoldTailLoss saddleGammaH 1 (17 / 10) saddleTheta <
        stockOwnLoss saddleGammaH 1 (17 / 10) saddleTheta x ∧
        stockOwnLoss saddleGammaH 1 (17 / 10) saddleTheta x <
          stockUseTailLoss (17 / 10) := by
      rw [saddle_holdTailLoss, saddle_ownLoss, saddle_useTailLoss]
      constructor <;> nlinarith [hb.2, hhalf]
    have hphi0 : stockOwnPhi saddleGammaH 1 (17 / 10) saddleTheta saddleBeta x = 0 :=
      (stockOwnFixedPoint_iff_phi hb.1 hb.2).1 hx
    set R : ℝ := x * (stockOwnLoss saddleGammaH 1 (17 / 10) saddleTheta x /
      stockUseTailLoss (17 / 10)) ^ 2 / (1 - x) with hRdef
    have hH : 0 < stockHoldTailLoss saddleGammaH 1 (17 / 10) saddleTheta := by
      rw [saddle_holdTailLoss]
      norm_num
    have hU : 0 < stockUseTailLoss (17 / 10) := by
      rw [saddle_useTailLoss]
      norm_num
    have hL : 0 < stockOwnLoss saddleGammaH 1 (17 / 10) saddleTheta x := hH.trans hm.1
    have hRpos : 0 < R := by
      rw [hRdef]
      exact div_pos (mul_pos hb.1 (sq_pos_of_pos (div_pos hL hU))) (by linarith [hb.2])
    have hlog : stockOwnPhi saddleGammaH 1 (17 / 10) saddleTheta saddleBeta x =
        Real.log R := by
      rw [hRdef]
      exact saddle_phi_eq_log hb.1 hb.2 hm
    have hlogzero : Real.log R = 0 := by
      linarith
    have hR1 : R = 1 := by
      rcases Real.log_eq_zero.mp hlogzero with h | h | h
      · exact absurd h hRpos.ne'
      · exact h
      · linarith
    have hratio : R - 1 = saddleCubic x / (140625 * (1 - x)) := by
      rw [hRdef, saddle_ownLoss, saddle_useTailLoss]
      unfold saddleCubic
      field_simp [(sub_pos.mpr hb.2).ne']
      ring
    have hden : (140625 * (1 - x) : ℝ) ≠ 0 := by
      have h1 : 0 < 1 - x := by linarith [hb.2]
      positivity
    have hcubic : saddleCubic x = 0 := by
      have h0 : saddleCubic x / (140625 * (1 - x)) = 0 := by
        rw [← hratio, hR1, sub_self]
      exact (div_eq_zero_iff.mp h0).resolve_right hden
    rw [saddleCubic_factor] at hcubic
    rcases mul_eq_zero.mp hcubic with h1 | h1
    · left
      rcases mul_eq_zero.mp h1 with h2 | h2
      · norm_num at h2
      · have hzero : x - 25 / 34 = 0 := by
          have := (pow_eq_zero_iff (n := 2) (by norm_num)).mp h2
          exact this
        linarith
    · right
      linarith
  · rintro (rfl | rfl)
    · exact saddle_fixed_double_root
    · exact saddle_fixed_high_root


/-- The left one-sided limit of the least branch at the saddle-node strength,
relative to `β ≥ 0`, equals the critical value `25 / 34`. -/
theorem saddle_leftLimitOn :
    leftLimitOn saddleL (Ici (0 : ℝ)) saddleBeta = 25 / 34 := by
  have hγh : 0 < saddleGammaH := saddleGammaH_pos
  have hθ : 0 < saddleTheta / 1 := by simpa using saddleTheta_pos
  have hγr : (0 : ℝ) ≤ 17 / 10 := by norm_num
  have hset : Ici (0 : ℝ) ∩ Iio saddleBeta = Ico 0 saddleBeta := by
    ext t
    simp [Set.mem_Ico, Set.mem_Ici, Set.mem_Iio]
  have hbdd_ico : BddAbove (saddleL '' Ico 0 saddleBeta) := by
    refine ⟨1, ?_⟩
    rintro z ⟨t, ht, rfl⟩
    exact (stockOwnLeast_mem hγh hθ hγr ht.1).2
  have hbdd_ioo : BddAbove (saddleL '' Ioo 0 saddleBeta) := by
    refine ⟨1, ?_⟩
    rintro z ⟨t, ht, rfl⟩
    exact (stockOwnLeast_mem hγh hθ hγr (le_of_lt ht.1)).2
  have hmem_ioo : (Ioo (0 : ℝ) saddleBeta).Nonempty :=
    ⟨saddleBeta / 2, ⟨by linarith [saddle_beta_pos], by linarith [saddle_beta_pos]⟩⟩
  have hmono_ioo : MonotoneOn saddleL (Ioo 0 saddleBeta) := by
    intro a ha c _ hac
    exact stockOwnLeast_mono_beta hγh hθ hγr (le_of_lt ha.1) hac
  have hEq : sSup (saddleL '' Ico 0 saddleBeta) =
      sSup (saddleL '' Ioo 0 saddleBeta) := by
    apply le_antisymm
    · refine csSup_le ⟨saddleL 0, ⟨0, ⟨le_rfl, saddle_beta_pos⟩, rfl⟩⟩ ?_
      rintro z ⟨t, ht, rfl⟩
      rcases eq_or_lt_of_le ht.1 with h0 | hpos
      · have ht0 : t = 0 := h0.symm
        subst ht0
        have hmem_mid : saddleL (saddleBeta / 2) ∈ saddleL '' Ioo 0 saddleBeta :=
          ⟨saddleBeta / 2, ⟨by linarith [saddle_beta_pos], by linarith [saddle_beta_pos]⟩, rfl⟩
        have hle_mid : saddleL 0 ≤ saddleL (saddleBeta / 2) :=
          stockOwnLeast_mono_beta hγh hθ hγr le_rfl (by linarith [saddle_beta_pos])
        exact hle_mid.trans (le_csSup hbdd_ioo hmem_mid)
      · have hmem : saddleL t ∈ saddleL '' Ioo 0 saddleBeta :=
          ⟨t, ⟨hpos, ht.2⟩, rfl⟩
        exact le_csSup hbdd_ioo hmem
    · rcases hmem_ioo with ⟨t0, ht0⟩
      refine csSup_le ⟨saddleL t0, ⟨t0, ht0, rfl⟩⟩ ?_
      rintro z ⟨t, ht, rfl⟩
      exact le_csSup hbdd_ico ⟨t, ⟨le_of_lt ht.1, ht.2⟩, rfl⟩
  have hlim_ioo : Tendsto saddleL (𝓝[<] saddleBeta)
      (𝓝 (sSup (saddleL '' Ioo 0 saddleBeta))) :=
    hmono_ioo.tendsto_nhdsWithin_Ioo_left hmem_ioo hbdd_ioo
  have hcont : Tendsto saddleL (𝓝[<] saddleBeta) (𝓝 (saddleL saddleBeta)) := by
    have h := continuousWithinAt_stockOwnLeast_left hγh hθ hγr saddle_beta_pos
    simpa [saddleL] using h.tendsto
  have huniq : sSup (saddleL '' Ioo 0 saddleBeta) = saddleL saddleBeta :=
    tendsto_nhds_unique hlim_ioo hcont
  unfold leftLimitOn
  rw [hset, hEq, huniq]
  simpa [saddleL] using saddle_least_critical

/-- The right one-sided limit of the least branch at the saddle-node strength,
relative to `β ≥ 0`, equals the separate high root `225 / 289` (not `3 / 4`). -/
theorem saddle_rightLimitOn :
    rightLimitOn saddleL (Ici (0 : ℝ)) saddleBeta = 225 / 289 := by
  have hγh : 0 < saddleGammaH := saddleGammaH_pos
  have hθ : 0 < saddleTheta / 1 := by simpa using saddleTheta_pos
  have hγr : (0 : ℝ) ≤ 17 / 10 := by norm_num
  have hset : Ici (0 : ℝ) ∩ Ioi saddleBeta = Ioi saddleBeta := by
    ext t
    constructor
    · intro ht
      exact ht.2
    · intro ht
      exact ⟨le_trans (le_of_lt saddle_beta_pos) (le_of_lt ht), ht⟩
  unfold rightLimitOn
  rw [hset]
  set R := sInf (saddleL '' Ioi saddleBeta) with hRdef
  have hne : (saddleL '' Ioi saddleBeta).Nonempty := by
    refine ⟨saddleL (saddleBeta + 1), ?_⟩
    exact ⟨saddleBeta + 1, show saddleBeta < saddleBeta + 1 by linarith, rfl⟩
  have hge : (3 / 4 : ℝ) ≤ R := by
    refine le_csInf hne ?_
    rintro z ⟨t, ht, rfl⟩
    exact (saddle_least_gt_three_quarters ht).le
  have hmono : MonotoneOn saddleL (Ioi saddleBeta) := by
    intro a ha c _ hac
    exact stockOwnLeast_mono_beta hγh hθ hγr
      (le_of_lt (saddle_beta_pos.trans ha)) hac
  have hbdd : BddBelow (saddleL '' Ioi saddleBeta) := by
    refine ⟨1 / 2, ?_⟩
    rintro z ⟨t, ht, rfl⟩
    exact (stockOwnLeast_mem hγh hθ hγr (le_of_lt (saddle_beta_pos.trans ht))).1
  have hR_tendsto : Tendsto saddleL (𝓝[>] saddleBeta) (𝓝 R) := by
    simpa [hRdef] using hmono.tendsto_nhdsGT hbdd
  have hb_tendsto : Tendsto (fun a : ℝ => a) (𝓝[>] saddleBeta) (𝓝 saddleBeta) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hfix : ∀ᶠ t in 𝓝[>] saddleBeta,
      stockOwnFixedPoint saddleGammaH 1 (17 / 10) saddleTheta t (saddleL t) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact stockOwnLeast_fixedPoint hγh hθ hγr (le_of_lt (saddle_beta_pos.trans ht))
  have hRfix : stockOwnFixedPoint saddleGammaH 1 (17 / 10) saddleTheta saddleBeta R :=
    stockOwnFixedPoint_of_tendsto_of_tendsto hγh.le hγr hb_tendsto hR_tendsto hfix
  have hR25 : R ≠ 25 / 34 := by
    intro heq
    have : (3 / 4 : ℝ) ≤ 25 / 34 := by
      calc
        (3 / 4 : ℝ) ≤ R := hge
        _ = 25 / 34 := heq
    norm_num at this
  rcases (saddle_fixedPoint_iff_critical R).1 hRfix with h | h
  · exact absurd h hR25
  · exact h


/-- At the saddle-node strength, the completed vertical section is exactly the
interval `[25/34, 225/289]`. -/
theorem saddle_completedGraph_section (y : ℝ) :
    (saddleBeta, y) ∈ completedGraphOn saddleL (Ici (0 : ℝ)) ↔
      y ∈ Icc (25 / 34) (225 / 289) := by
  unfold completedGraphOn
  change (saddleBeta ∈ Ici (0 : ℝ) ∧
      leftLimitOn saddleL (Ici (0 : ℝ)) saddleBeta ≤ y ∧
      y ≤ rightLimitOn saddleL (Ici (0 : ℝ)) saddleBeta) ↔
    y ∈ Icc (25 / 34) (225 / 289)
  rw [saddle_leftLimitOn, saddle_rightLimitOn]
  simp [saddle_beta_pos.le, Set.mem_Icc]

/-- Every strength strictly above the saddle node forces the least fixed point
to lie at or above the high root `225 / 289` (strictly stronger than `> 3/4`). -/
theorem saddle_least_ge_high_of_beta_gt {t : ℝ} (ht : saddleBeta < t) :
    (225 / 289 : ℝ) ≤ saddleL t := by
  have hγh : 0 < saddleGammaH := saddleGammaH_pos
  have hθ : 0 < saddleTheta / 1 := by simpa using saddleTheta_pos
  have hγr : (0 : ℝ) ≤ 17 / 10 := by norm_num
  have hset : Ici (0 : ℝ) ∩ Ioi saddleBeta = Ioi saddleBeta := by
    ext u
    constructor
    · intro hu
      exact hu.2
    · intro hu
      exact ⟨le_trans (le_of_lt saddle_beta_pos) (le_of_lt hu), hu⟩
  have hR : sInf (saddleL '' Ioi saddleBeta) = 225 / 289 := by
    have h := saddle_rightLimitOn
    unfold rightLimitOn at h
    rwa [hset] at h
  have hbdd : BddBelow (saddleL '' Ioi saddleBeta) := by
    refine ⟨1 / 2, ?_⟩
    rintro z ⟨u, hu, rfl⟩
    exact (stockOwnLeast_mem hγh hθ hγr
      (le_of_lt (saddle_beta_pos.trans hu))).1
  have hmem : saddleL t ∈ saddleL '' Ioi saddleBeta := ⟨t, ht, rfl⟩
  have hle := csInf_le hbdd hmem
  rwa [hR] at hle

/-- At the saddle-node slice, a point is in the closure of the fixed-point set
exactly when its second coordinate is one of the two fixed points `25/34` and
`225/289`. -/
theorem saddle_mem_closure_stockOwnS_slice_iff (y : ℝ) :
    (saddleBeta, y) ∈ closure (stockOwnS saddleGammaH 1 (17 / 10) saddleTheta) ↔
      y = 25 / 34 ∨ y = 225 / 289 := by
  constructor
  · intro hcl
    rcases mem_closure_iff_seq_limit.mp hcl with ⟨p, hpS, hpt⟩
    have hβ : Tendsto (fun n => (p n).1) atTop (𝓝 saddleBeta) := by
      simpa [Function.comp_def] using
        ((continuous_fst (X := ℝ) (Y := ℝ)).tendsto (saddleBeta, y)).comp hpt
    have hy : Tendsto (fun n => (p n).2) atTop (𝓝 y) := by
      simpa [Function.comp_def] using
        ((continuous_snd (X := ℝ) (Y := ℝ)).tendsto (saddleBeta, y)).comp hpt
    have hfix : ∀ᶠ n in atTop,
        stockOwnFixedPoint saddleGammaH 1 (17 / 10) saddleTheta (p n).1 (p n).2 :=
      Eventually.of_forall (fun n => (hpS n).2.2.2)
    have hlim : stockOwnFixedPoint saddleGammaH 1 (17 / 10) saddleTheta saddleBeta y :=
      stockOwnFixedPoint_of_tendsto_of_tendsto saddleGammaH_pos.le (by norm_num)
        hβ hy hfix
    exact (saddle_fixedPoint_iff_critical y).1 hlim
  · rintro (rfl | rfl)
    · exact subset_closure ⟨saddle_beta_pos.le, by norm_num, by norm_num,
        saddle_fixed_double_root⟩
    · exact subset_closure ⟨saddle_beta_pos.le, by norm_num, by norm_num,
        saddle_fixed_high_root⟩

/-- Every point strictly between the two critical fixed points in the completed
vertical section is not even a limit of fixed points. -/
theorem saddle_interior_not_mem_closure_stockOwnS {y : ℝ}
    (hlo : (25 / 34 : ℝ) < y) (hhi : y < 225 / 289) :
    (saddleBeta, y) ∉ closure (stockOwnS saddleGammaH 1 (17 / 10) saddleTheta) := by
  intro h
  rcases (saddle_mem_closure_stockOwnS_slice_iff y).1 h with h' | h' <;> linarith

/-- The completed graph of the least branch is not contained in the closure of
the fixed-point set: the point `(saddleBeta, 3/4)` is a counterexample. -/
theorem saddle_completedGraph_not_subset_closure_stockOwnS :
    ¬ completedGraphOn saddleL (Ici (0 : ℝ)) ⊆
      closure (stockOwnS saddleGammaH 1 (17 / 10) saddleTheta) := by
  intro hsub
  have hmem : (saddleBeta, (3 / 4 : ℝ)) ∈ completedGraphOn saddleL (Ici (0 : ℝ)) := by
    refine (saddle_completedGraph_section (3 / 4)).2 ?_
    rw [Set.mem_Icc]
    constructor <;> norm_num
  exact saddle_interior_not_mem_closure_stockOwnS (by norm_num) (by norm_num)
    (hsub hmem)

/-- The graph of the least branch on the nonnegative strength domain. -/
def saddleGraph : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Ici (0 : ℝ) ∧ p.2 = saddleL p.1}

/-- The completed-graph point `(saddleBeta, 3/4)` is not a limit of graph points:
the graph closure and the completed graph are genuinely different. -/
theorem saddle_completedGraph_point_not_mem_closure_graph :
    (saddleBeta, (3 / 4 : ℝ)) ∈ completedGraphOn saddleL (Ici (0 : ℝ)) ∧
      (saddleBeta, (3 / 4 : ℝ)) ∉ closure saddleGraph := by
  constructor
  · refine (saddle_completedGraph_section (3 / 4)).2 ?_
    rw [Set.mem_Icc]
    constructor <;> norm_num
  · intro hcl
    have hγh : 0 < saddleGammaH := saddleGammaH_pos
    have hθ : 0 < saddleTheta / 1 := by simpa using saddleTheta_pos
    have hγr : (0 : ℝ) ≤ 17 / 10 := by norm_num
    have hLβ : saddleL saddleBeta = 25 / 34 := by
      simpa [saddleL] using saddle_least_critical
    rcases mem_closure_iff_seq_limit.mp hcl with ⟨p, hpG, hpt⟩
    have hβ : Tendsto (fun n => (p n).1) atTop (𝓝 saddleBeta) := by
      simpa [Function.comp_def] using
        ((continuous_fst (X := ℝ) (Y := ℝ)).tendsto (saddleBeta, (3 / 4 : ℝ))).comp hpt
    have hLval : Tendsto (fun n => (p n).2) atTop (𝓝 (3 / 4 : ℝ)) := by
      simpa [Function.comp_def] using
        ((continuous_snd (X := ℝ) (Y := ℝ)).tendsto (saddleBeta, (3 / 4 : ℝ))).comp hpt
    have hcases : (∃ᶠ n in atTop, (p n).1 < saddleBeta) ∨
        (∃ᶠ n in atTop, (p n).1 = saddleBeta) ∨
        (∃ᶠ n in atTop, saddleBeta < (p n).1) := by
      by_contra h
      have hA : ¬ (∃ᶠ n in atTop, (p n).1 < saddleBeta) := fun hA => h (Or.inl hA)
      have hB : ¬ (∃ᶠ n in atTop, (p n).1 = saddleBeta) :=
        fun hB => h (Or.inr (Or.inl hB))
      have hC : ¬ (∃ᶠ n in atTop, saddleBeta < (p n).1) :=
        fun hC => h (Or.inr (Or.inr hC))
      have eA := not_frequently.mp hA
      have eB := not_frequently.mp hB
      have eC := not_frequently.mp hC
      have hfalse : ∀ᶠ n : ℕ in atTop, False := by
        filter_upwards [eA, eB, eC] with n hnA hnB hnC
        have hge : saddleBeta ≤ (p n).1 := le_of_not_gt hnA
        have hle : (p n).1 ≤ saddleBeta := le_of_not_gt hnC
        exact hnB (le_antisymm hle hge)
      rcases hfalse.exists with ⟨n, hn⟩
      exact hn
    rcases hcases with hf | hf | hf
    · have hfreq : ∃ᶠ n in atTop, (p n).2 ≤ (25 / 34 : ℝ) := by
        refine hf.mono ?_
        intro n hn
        have hmono : saddleL (p n).1 ≤ saddleL saddleBeta :=
          stockOwnLeast_mono_beta hγh hθ hγr (hpG n).1 (le_of_lt hn)
        calc
          (p n).2 = saddleL (p n).1 := (hpG n).2
          _ ≤ saddleL saddleBeta := hmono
          _ = 25 / 34 := hLβ
      have hle : (3 / 4 : ℝ) ≤ 25 / 34 := le_of_tendsto_of_frequently hLval hfreq
      norm_num at hle
    · have hfreq : ∃ᶠ n in atTop, (p n).2 = (25 / 34 : ℝ) := by
        refine hf.mono ?_
        intro n hn
        calc
          (p n).2 = saddleL (p n).1 := (hpG n).2
          _ = saddleL saddleBeta := by rw [hn]
          _ = 25 / 34 := hLβ
      have hfreq_le : ∃ᶠ n in atTop, (p n).2 ≤ (25 / 34 : ℝ) :=
        hfreq.mono fun _ hn => le_of_eq hn
      have hle : (3 / 4 : ℝ) ≤ 25 / 34 := le_of_tendsto_of_frequently hLval hfreq_le
      norm_num at hle
    · have hfreq : ∃ᶠ n in atTop, (225 / 289 : ℝ) ≤ (p n).2 := by
        refine hf.mono ?_
        intro n hn
        calc
          (225 / 289 : ℝ) ≤ saddleL (p n).1 := saddle_least_ge_high_of_beta_gt hn
          _ = (p n).2 := (hpG n).2.symm
      have hle : (225 / 289 : ℝ) ≤ 3 / 4 := ge_of_tendsto_of_frequently hLval hfreq
      norm_num at hle

/-- The vertical slice of the bounded fixed-point set `stockOwnS` at the
saddle-node strength is exactly the two critical fixed points. -/
theorem saddle_stockOwnS_slice_iff (y : ℝ) :
    (saddleBeta, y) ∈ stockOwnS saddleGammaH 1 (17 / 10) saddleTheta ↔
      y = 25 / 34 ∨ y = 225 / 289 := by
  constructor
  · intro hp
    exact (saddle_fixedPoint_iff_critical y).1 hp.2.2.2
  · rintro (rfl | rfl)
    · exact ⟨saddle_beta_pos.le, by norm_num, by norm_num, saddle_fixed_double_root⟩
    · exact ⟨saddle_beta_pos.le, by norm_num, by norm_num, saddle_fixed_high_root⟩

end SafeAgents.StockChain.OwnFixedPoint.CompletedLimitPoints




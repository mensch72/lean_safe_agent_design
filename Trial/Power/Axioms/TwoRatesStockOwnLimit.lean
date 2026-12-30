import Trial.Power.Axioms.TwoRatesStockOwnRegularity

namespace SafeAgents.StockChain.OwnFixedPoint

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval Filter
open scoped Topology

variable {γh ζ γr η β x : ℝ}

/-! ## The kink difference and the logistic form of the map -/

/-- The difference of the two active shortfalls, i.e. the exponent in the
logistic form of the own-reference map. -/
noncomputable def stockOwnDelta (γh ζ γr η x : ℝ) : ℝ :=
  max 0 (stockOwnRef γh ζ γr η x - stockHoldAfter γh ζ γr η) -
    max 0 (stockOwnRef γh ζ γr η x - stockUseAfter γr)

/-- Difference of the two power scores. -/
lemma stockPowerScore_sub (β r ℓh ℓu : ℝ) :
    stockPowerScore β r ℓu - stockPowerScore β r ℓh =
      β * (max 0 (r - ℓh) - max 0 (r - ℓu)) := by
  unfold stockPowerScore
  ring

/-- The own-reference map in logistic form. -/
theorem stockOwnNext_eq_exp (γh ζ γr η β x : ℝ) :
    stockOwnNext γh ζ γr η β x =
      1 / (1 + Real.exp (β * stockOwnDelta γh ζ γr η x)) := by
  unfold stockOwnNext stockOwnDelta
  have hsub : β * (max 0 (stockOwnRef γh ζ γr η x - stockHoldAfter γh ζ γr η) -
      max 0 (stockOwnRef γh ζ γr η x - stockUseAfter γr)) =
      stockPowerScore β (stockOwnRef γh ζ γr η x) (stockUseAfter γr) -
        stockPowerScore β (stockOwnRef γh ζ γr η x) (stockHoldAfter γh ζ γr η) := by
    rw [stockPowerScore_sub]
  rw [hsub, Real.exp_sub]
  set a := Real.exp (stockPowerScore β (stockOwnRef γh ζ γr η x) (stockHoldAfter γh ζ γr η))
  set b := Real.exp (stockPowerScore β (stockOwnRef γh ζ γr η x) (stockUseAfter γr))
  have ha : 0 < a := Real.exp_pos _
  have hb : 0 < b := Real.exp_pos _
  have hab : a + b ≠ 0 := by positivity
  rw [div_eq_iff hab]
  field_simp [ha.ne']

/-- The own-reference map in the logistic function of `-β Δ`. -/
lemma stockOwnNext_eq_logistic (γh ζ γr η β x : ℝ) :
    stockOwnNext γh ζ γr η β x =
      NoDiscount.stockLogistic (-(β * stockOwnDelta γh ζ γr η x)) := by
  rw [stockOwnNext_eq_exp]
  unfold NoDiscount.stockLogistic
  rw [neg_neg]

/-- Fixed points are exactly the zeros of `β Δ - log((1-x)/x)` on `(0,1)`. -/
theorem stockOwnFixedPoint_iff_log {γh ζ γr η : ℝ} {β x : ℝ} :
    stockOwnFixedPoint γh ζ γr η β x ↔
      0 < x ∧ x < 1 ∧ β * stockOwnDelta γh ζ γr η x = Real.log ((1 - x) / x) := by
  constructor
  · intro hx
    have hb := stockOwnFixedPoint_bounds hx
    refine ⟨hb.1, hb.2, ?_⟩
    have hfix : x = 1 / (1 + Real.exp (β * stockOwnDelta γh ζ γr η x)) := by
      have h := hx
      unfold stockOwnFixedPoint at h
      rwa [stockOwnNext_eq_exp] at h
    have hexp : 0 < Real.exp (β * stockOwnDelta γh ζ γr η x) := Real.exp_pos _
    have hden : (0 : ℝ) < 1 + Real.exp (β * stockOwnDelta γh ζ γr η x) := by linarith
    have hratio : (1 - x) / x = Real.exp (β * stockOwnDelta γh ζ γr η x) := by
      conv_lhs => rw [hfix]
      field_simp [hden.ne']
      ring
    rw [hratio, Real.log_exp]
  · rintro ⟨hx0, hx1, hlog⟩
    unfold stockOwnFixedPoint
    rw [stockOwnNext_eq_exp]
    have hpos : 0 < (1 - x) / x := div_pos (by linarith) hx0
    have hexp : Real.exp (β * stockOwnDelta γh ζ γr η x) = (1 - x) / x := by
      rw [hlog, Real.exp_log hpos]
    rw [hexp]
    field_simp [hx0.ne']
    ring

/-! ## Positivity of the mixed loss (the pure losses are in `TwoRatesStockOwnRegularity.lean`) -/

lemma stockOwnLoss_pos_on (hγh : 0 ≤ γh) (hγr : 0 ≤ γr)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 < stockOwnLoss γh ζ γr η x := by
  unfold stockOwnLoss
  have hH := stockHoldLoss_pos (ζ := ζ) (η := η) hγh hγr
  have hU := stockUseLoss_pos (ζ := ζ) (η := η) hγh hγr
  rcases lt_or_eq_of_le hx1 with hlt | rfl
  · have hUx : 0 < (1 - x) * stockUseLoss γh ζ γr η :=
      mul_pos (by linarith) hU
    have hHx : 0 ≤ x * stockHoldLoss γh ζ γr η := mul_nonneg hx0 hH.le
    linarith
  · simp [hH]

lemma stockOwnLoss_continuousOn (_hγh : 0 ≤ γh) (_hγr : 0 ≤ γr) :
    ContinuousOn (fun x => stockOwnLoss γh ζ γr η x) (Set.Icc 0 1) := by
  unfold stockOwnLoss
  fun_prop

lemma stockOwnRef_continuousOn (hγh : 0 ≤ γh) (hγr : 0 ≤ γr) :
    ContinuousOn (fun x => stockOwnRef γh ζ γr η x) (Set.Icc 0 1) := by
  unfold stockOwnRef
  apply ContinuousOn.neg
  refine (Real.continuousOn_logb (b := 2)).comp (stockOwnLoss_continuousOn hγh hγr) ?_
  intro x hx
  exact (stockOwnLoss_pos_on hγh hγr hx.1 hx.2).ne'

lemma stockOwnDelta_continuousOn (hγh : 0 ≤ γh) (hγr : 0 ≤ γr) :
    ContinuousOn (fun x => stockOwnDelta γh ζ γr η x) (Set.Icc 0 1) := by
  unfold stockOwnDelta
  have hr := stockOwnRef_continuousOn (ζ := ζ) (η := η) hγh hγr
  have h1 : ContinuousOn (fun x => max 0 (stockOwnRef γh ζ γr η x - stockHoldAfter γh ζ γr η))
      (Set.Icc 0 1) :=
    ContinuousOn.sup continuousOn_const (hr.sub continuousOn_const)
  have h2 : ContinuousOn (fun x => max 0 (stockOwnRef γh ζ γr η x - stockUseAfter γr))
      (Set.Icc 0 1) :=
    ContinuousOn.sup continuousOn_const (hr.sub continuousOn_const)
  exact h1.sub h2

lemma stockOwnRef_strictMonoOn (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr) :
    StrictMonoOn (fun x => stockOwnRef γh ζ γr η x) (Set.Icc 0 1) := by
  intro a ha b hb hab
  have hH := stockHoldLoss_lt_stockUseLoss (ζ := ζ) (η := η) hγh hθ hγr
  have hapos := stockOwnLoss_pos_on (ζ := ζ) (η := η) hγh.le hγr.le ha.1 ha.2
  have hbpos := stockOwnLoss_pos_on (ζ := ζ) (η := η) hγh.le hγr.le hb.1 hb.2
  unfold stockOwnRef
  rw [neg_lt_neg_iff, Real.logb_lt_logb_iff (by norm_num) hbpos hapos]
  unfold stockOwnLoss
  nlinarith


/-! ## Elementary properties of the kink difference -/

section Delta

lemma stockOwnDelta_eq_zero_of_le
    (hℓ : stockUseAfter γr ≤ stockHoldAfter γh ζ γr η)
    (h : stockOwnRef γh ζ γr η x ≤ stockUseAfter γr) :
    stockOwnDelta γh ζ γr η x = 0 := by
  unfold stockOwnDelta
  rw [max_eq_left (by linarith : stockOwnRef γh ζ γr η x - stockHoldAfter γh ζ γr η ≤ 0),
    max_eq_left (by linarith : stockOwnRef γh ζ γr η x - stockUseAfter γr ≤ 0)]
  ring

lemma stockOwnDelta_nonpos
    (hℓ : stockUseAfter γr ≤ stockHoldAfter γh ζ γr η) :
    stockOwnDelta γh ζ γr η x ≤ 0 := by
  unfold stockOwnDelta
  have h : max 0 (stockOwnRef γh ζ γr η x - stockHoldAfter γh ζ γr η) ≤
      max 0 (stockOwnRef γh ζ γr η x - stockUseAfter γr) :=
    max_le_max_left 0 (by linarith)
  linarith

lemma stockOwnDelta_ge_neg
    (hℓ : stockUseAfter γr ≤ stockHoldAfter γh ζ γr η) :
    -(stockHoldAfter γh ζ γr η - stockUseAfter γr) ≤ stockOwnDelta γh ζ γr η x := by
  unfold stockOwnDelta
  rcases le_total (stockOwnRef γh ζ γr η x) (stockUseAfter γr) with h | h
  · rw [max_eq_left (by linarith : stockOwnRef γh ζ γr η x - stockUseAfter γr ≤ 0),
      max_eq_left (by linarith : stockOwnRef γh ζ γr η x - stockHoldAfter γh ζ γr η ≤ 0)]
    linarith
  · rcases le_total (stockOwnRef γh ζ γr η x) (stockHoldAfter γh ζ γr η) with h' | h'
    · rw [max_eq_right (by linarith : 0 ≤ stockOwnRef γh ζ γr η x - stockUseAfter γr),
        max_eq_left (by linarith : stockOwnRef γh ζ γr η x - stockHoldAfter γh ζ γr η ≤ 0)]
      linarith
    · rw [max_eq_right (by linarith : 0 ≤ stockOwnRef γh ζ γr η x - stockUseAfter γr),
        max_eq_right (by linarith : 0 ≤ stockOwnRef γh ζ γr η x - stockHoldAfter γh ζ γr η)]
      linarith

lemma stockOwnDelta_eq_zero_iff
    (hℓ : stockUseAfter γr < stockHoldAfter γh ζ γr η) :
    stockOwnDelta γh ζ γr η x = 0 ↔ stockOwnRef γh ζ γr η x ≤ stockUseAfter γr := by
  constructor
  · intro h
    by_contra hgt
    have hgt' : stockUseAfter γr < stockOwnRef γh ζ γr η x := lt_of_not_ge hgt
    unfold stockOwnDelta at h
    rcases le_total (stockOwnRef γh ζ γr η x) (stockHoldAfter γh ζ γr η) with h2 | h2
    · rw [max_eq_right (by linarith : 0 ≤ stockOwnRef γh ζ γr η x - stockUseAfter γr),
        max_eq_left (by linarith : stockOwnRef γh ζ γr η x - stockHoldAfter γh ζ γr η ≤ 0)] at h
      linarith
    · rw [max_eq_right (by linarith : 0 ≤ stockOwnRef γh ζ γr η x - stockUseAfter γr),
        max_eq_right (by linarith : 0 ≤ stockOwnRef γh ζ γr η x - stockHoldAfter γh ζ γr η)] at h
      linarith
  · intro h
    exact stockOwnDelta_eq_zero_of_le hℓ.le h

lemma stockOwnDelta_eq_of_between
    (h1 : stockUseAfter γr ≤ stockOwnRef γh ζ γr η x)
    (h2 : stockOwnRef γh ζ γr η x ≤ stockHoldAfter γh ζ γr η) :
    stockOwnDelta γh ζ γr η x = -(stockOwnRef γh ζ γr η x - stockUseAfter γr) := by
  unfold stockOwnDelta
  rw [max_eq_right (by linarith : 0 ≤ stockOwnRef γh ζ γr η x - stockUseAfter γr),
    max_eq_left (by linarith : stockOwnRef γh ζ γr η x - stockHoldAfter γh ζ γr η ≤ 0)]
  ring

lemma stockOwnDelta_eq_of_ge
    (hℓ : stockUseAfter γr ≤ stockHoldAfter γh ζ γr η)
    (h : stockHoldAfter γh ζ γr η ≤ stockOwnRef γh ζ γr η x) :
    stockOwnDelta γh ζ γr η x = -(stockHoldAfter γh ζ γr η - stockUseAfter γr) := by
  unfold stockOwnDelta
  rw [max_eq_right (by linarith : 0 ≤ stockOwnRef γh ζ γr η x - stockUseAfter γr),
    max_eq_right (by linarith : 0 ≤ stockOwnRef γh ζ γr η x - stockHoldAfter γh ζ γr η)]
  ring

end Delta


/-! ## The fixed-point function `φ(x) = β Δ(x) - log((1-x)/x)` -/

noncomputable def stockOwnPhi (γh ζ γr η β x : ℝ) : ℝ :=
  β * stockOwnDelta γh ζ γr η x - Real.log ((1 - x) / x)

lemma stockOwnFixedPoint_iff_phi {γh ζ γr η : ℝ} {β x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    stockOwnFixedPoint γh ζ γr η β x ↔ stockOwnPhi γh ζ γr η β x = 0 := by
  rw [stockOwnFixedPoint_iff_log]
  unfold stockOwnPhi
  constructor
  · rintro ⟨_, _, h⟩
    linarith
  · intro h
    exact ⟨hx0, hx1, by linarith⟩

lemma stockOwnPhi_continuousOn (hγh : 0 ≤ γh) (hγr : 0 ≤ γr)
    {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    ContinuousOn (fun x => stockOwnPhi γh ζ γr η β x) (Set.Icc a b) := by
  unfold stockOwnPhi
  have hsub : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 :=
    Set.Icc_subset_Icc ha.le hb.le
  have hΔ : ContinuousOn (fun x => stockOwnDelta γh ζ γr η x) (Set.Icc a b) :=
    (stockOwnDelta_continuousOn (ζ := ζ) (η := η) hγh hγr).mono hsub
  have hnum : ContinuousOn (fun x : ℝ => 1 - x) (Set.Icc a b) := by fun_prop
  have hden : ContinuousOn (fun x : ℝ => x) (Set.Icc a b) := continuousOn_id
  have hrat : ContinuousOn (fun x : ℝ => (1 - x) / x) (Set.Icc a b) :=
    hnum.div hden (fun x hx => by linarith [hx.1, ha])
  have hlog : ContinuousOn (fun x : ℝ => Real.log ((1 - x) / x)) (Set.Icc a b) :=
    hrat.log (fun x hx => (div_pos (by linarith [hx.2, hb]) (by linarith [hx.1, ha])).ne')
  exact (continuousOn_const.mul hΔ).sub hlog


/-! ## Cluster points at large strength -/

/-- If the own reference at `1/2` is strictly below the use continuation power, then
the point `1/2` is an isolated fixed point (for every strength). -/
theorem stockOwnFixedPoint_half_isolated
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 ≤ γr)
    (href : stockOwnRef γh ζ γr η (1 / 2) < stockUseAfter γr) :
    ∃ δ > 0, ∀ x, |x - 1 / 2| < δ → ∀ β,
      stockOwnFixedPoint γh ζ γr η β x → x = 1 / 2 := by
  have hcont : ContinuousWithinAt (fun y => stockOwnRef γh ζ γr η y) (Set.Icc 0 1) (1 / 2) :=
    (stockOwnRef_continuousOn (ζ := ζ) (η := η) hγh.le hγr).continuousWithinAt (by norm_num)
  rw [Metric.continuousWithinAt_iff] at hcont
  obtain ⟨δ, hδpos, hδ⟩ := hcont (stockUseAfter γr - stockOwnRef γh ζ γr η (1 / 2)) (by linarith)
  refine ⟨min δ (1 / 2), lt_min hδpos (by norm_num), ?_⟩
  intro x hxdist β hxfix
  have hx_bounds := stockOwnFixedPoint_bounds hxfix
  have hxmem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx_bounds.1.le, hx_bounds.2.le⟩
  have hdist : dist x (1 / 2) < δ := by
    rw [Real.dist_eq]
    exact lt_of_lt_of_le hxdist (min_le_left _ _)
  have hclose := hδ hxmem hdist
  rw [Real.dist_eq] at hclose
  have hrlt : stockOwnRef γh ζ γr η x < stockUseAfter γr := by
    have := abs_lt.mp hclose
    linarith
  have hℓ : stockUseAfter γr < stockHoldAfter γh ζ γr η :=
    stockHoldAfter_gt_stockUseAfter hγh hθ hγr
  have hΔ0 : stockOwnDelta γh ζ γr η x = 0 :=
    stockOwnDelta_eq_zero_of_le hℓ.le hrlt.le
  have hfix := hxfix
  unfold stockOwnFixedPoint at hfix
  rw [stockOwnNext_eq_exp, hΔ0, mul_zero, Real.exp_zero] at hfix
  rw [hfix]
  norm_num

/-- **Cluster points of fixed points at large strength.** Any limit of own-reference
fixed points with strength tending to infinity lies in `[1/2,1]`; a limit different from
`1` has own reference at most the use continuation power, and a limit different from both
`1` and `1/2` has own reference exactly equal to the use continuation power. -/
theorem stockOwnFixedPoint_cluster
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    {βs xs : ℕ → ℝ} {x : ℝ}
    (hβ : Tendsto βs atTop atTop)
    (hfix : ∀ n, stockOwnFixedPoint γh ζ γr η (βs n) (xs n))
    (hx : Tendsto xs atTop (𝓝 x)) :
    1 / 2 ≤ x ∧ x ≤ 1 ∧
      (x ≠ 1 → stockOwnRef γh ζ γr η x ≤ stockUseAfter γr) ∧
      (x ≠ 1 → x ≠ 1 / 2 → stockOwnRef γh ζ γr η x = stockUseAfter γr) := by
  have hℓ : stockUseAfter γr < stockHoldAfter γh ζ γr η :=
    stockHoldAfter_gt_stockUseAfter hγh hθ hγr.le
  have hβ0 : ∀ᶠ n in atTop, 0 ≤ βs n := hβ.eventually (Filter.eventually_ge_atTop 0)
  have hxs_bounds : ∀ n, 0 < xs n ∧ xs n < 1 := fun n => stockOwnFixedPoint_bounds (hfix n)
  have hxs_half : ∀ᶠ n in atTop, 1 / 2 ≤ xs n :=
    hβ0.mono (fun n hn => stockOwnFixedPoint_ge_half hγh hθ hγr.le hn (hfix n))
  have hxhalf : 1 / 2 ≤ x := ge_of_tendsto hx hxs_half
  have hxone : x ≤ 1 := le_of_tendsto hx (Filter.Eventually.of_forall
    (fun n => (hxs_bounds n).2.le))
  have hxmem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, hxone⟩
  have hxw : Tendsto xs atTop (𝓝[Set.Icc (0 : ℝ) 1] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨hx, Filter.Eventually.of_forall
      (fun n => ⟨(hxs_bounds n).1.le, (hxs_bounds n).2.le⟩)⟩
  have hΔcont_at : ContinuousWithinAt (fun y => stockOwnDelta γh ζ γr η y)
      (Set.Icc (0 : ℝ) 1) x :=
    (stockOwnDelta_continuousOn (ζ := ζ) (η := η) hγh.le hγr.le).continuousWithinAt hxmem
  have hΔtend : Tendsto (fun n => stockOwnDelta γh ζ γr η (xs n)) atTop
      (𝓝 (stockOwnDelta γh ζ γr η x)) :=
    hΔcont_at.tendsto.comp hxw
  have hRcont_at : ContinuousWithinAt (fun y => stockOwnRef γh ζ γr η y)
      (Set.Icc (0 : ℝ) 1) x :=
    (stockOwnRef_continuousOn (ζ := ζ) (η := η) hγh.le hγr.le).continuousWithinAt hxmem
  have hRtend : Tendsto (fun n => stockOwnRef γh ζ γr η (xs n)) atTop
      (𝓝 (stockOwnRef γh ζ γr η x)) :=
    hRcont_at.tendsto.comp hxw
  have hnotone : x ≠ 1 → stockOwnRef γh ζ γr η x ≤ stockUseAfter γr := by
    intro hx1
    by_contra hnotle
    have hgt : stockUseAfter γr < stockOwnRef γh ζ γr η x := lt_of_not_ge hnotle
    have hΔneg : stockOwnDelta γh ζ γr η x < 0 := by
      rcases le_total (stockOwnRef γh ζ γr η x) (stockHoldAfter γh ζ γr η) with h2 | h2
      · rw [stockOwnDelta_eq_of_between hgt.le h2]
        linarith
      · rw [stockOwnDelta_eq_of_ge hℓ.le h2]
        linarith
    set d : ℝ := stockOwnDelta γh ζ γr η x / 2 with hd_def
    have hdneg : d < 0 := by rw [hd_def]; linarith
    have hmemd : Set.Iio d ∈ 𝓝 (stockOwnDelta γh ζ γr η x) := by
      apply Iio_mem_nhds
      rw [hd_def]
      linarith
    have hevΔ : ∀ᶠ n in atTop, stockOwnDelta γh ζ γr η (xs n) < d :=
      hΔtend.eventually hmemd
    have hev : ∀ᶠ n in atTop, 0 ≤ βs n ∧ stockOwnDelta γh ζ γr η (xs n) < d :=
      hβ0.and hevΔ
    have hgd : Tendsto (fun n => βs n * d) atTop atBot := by
      have hg : Tendsto (fun n => βs n * (-d)) atTop atTop :=
        hβ.atTop_mul_const (by linarith)
      have hneg : Tendsto (fun n => -(βs n * (-d))) atTop atBot :=
        tendsto_neg_atBot_iff.mpr hg
      refine hneg.congr' (Filter.Eventually.of_forall (fun n => ?_))
      ring
    have hexp0 : Tendsto (fun n => Real.exp (βs n * d)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hgd
    have hden : Tendsto (fun n => 1 + Real.exp (βs n * d)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hexp0
    have hgt_tend : Tendsto (fun n => 1 / (1 + Real.exp (βs n * d))) atTop (𝓝 1) := by
      have hconst : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
      have hdiv := hconst.div hden (by norm_num : (1 : ℝ) ≠ 0)
      convert hdiv using 1
      ext n
      simp
    have hev_le : ∀ᶠ n in atTop, 1 / (1 + Real.exp (βs n * d)) ≤ xs n := by
      apply hev.mono
      intro n hn
      have hβn : 0 ≤ βs n := hn.1
      have hΔn : stockOwnDelta γh ζ γr η (xs n) < d := hn.2
      have hle : βs n * stockOwnDelta γh ζ γr η (xs n) ≤ βs n * d :=
        mul_le_mul_of_nonneg_left hΔn.le hβn
      have hexp_le : Real.exp (βs n * stockOwnDelta γh ζ γr η (xs n)) ≤
          Real.exp (βs n * d) := Real.exp_le_exp.mpr hle
      have hden_le : 1 + Real.exp (βs n * stockOwnDelta γh ζ γr η (xs n)) ≤
          1 + Real.exp (βs n * d) := by linarith
      have hden_pos : 0 < 1 + Real.exp (βs n * stockOwnDelta γh ζ γr η (xs n)) := by positivity
      have hinv : 1 / (1 + Real.exp (βs n * d)) ≤
          1 / (1 + Real.exp (βs n * stockOwnDelta γh ζ γr η (xs n))) :=
        one_div_le_one_div_of_le hden_pos hden_le
      have hxfixn : xs n =
          1 / (1 + Real.exp (βs n * stockOwnDelta γh ζ γr η (xs n))) := by
        have h := hfix n
        unfold stockOwnFixedPoint at h
        rwa [stockOwnNext_eq_exp] at h
      rw [hxfixn]
      exact hinv
    have hxs_one : Tendsto xs atTop (𝓝 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hgt_tend tendsto_const_nhds ?_ ?_
      · exact hev_le
      · exact Filter.Eventually.of_forall (fun n => (hxs_bounds n).2.le)
    exact hx1 (tendsto_nhds_unique hx hxs_one)
  refine ⟨hxhalf, hxone, hnotone, ?_⟩
  intro hx1 hxhalf'
  have hle := hnotone hx1
  have hle' : stockOwnRef γh ζ γr η x ≤ stockUseAfter γr := hle
  rcases lt_or_eq_of_le hle' with hlt | heq
  · exfalso
    have hevR : ∀ᶠ n in atTop, stockOwnRef γh ζ γr η (xs n) < stockUseAfter γr :=
      hRtend.eventually (Iio_mem_nhds hlt)
    have hev_half : ∀ᶠ n in atTop, xs n = 1 / 2 := by
      apply hevR.mono
      intro n hn
      have hΔ0 : stockOwnDelta γh ζ γr η (xs n) = 0 :=
        stockOwnDelta_eq_zero_of_le hℓ.le hn.le
      have h := hfix n
      unfold stockOwnFixedPoint at h
      rw [stockOwnNext_eq_exp, hΔ0, mul_zero, Real.exp_zero] at h
      rw [h]
      norm_num
    have hxs_half_tend : Tendsto xs atTop (𝓝 (1 / 2)) :=
      Tendsto.congr' (hev_half.mono (fun n hn => hn.symm)) tendsto_const_nhds
    exact hxhalf' (tendsto_nhds_unique hx hxs_half_tend)
  · exact heq


/-! ## Quantitative lower bounds when the reference at `1/2` exceeds the use power -/

/-- A fixed point whose own reference is at least `r₀ > ℓ_use` is bounded below by the
logistic of `β` times the active shortfall `min (r₀ - ℓ_use) (ℓ_hold - ℓ_use)`. -/
lemma stockOwnFixedPoint_ge_logistic_of_le
    (hℓ : stockUseAfter γr < stockHoldAfter γh ζ γr η)
    {r0 : ℝ} (hr0 : stockUseAfter γr < r0)
    {β x : ℝ} (hβ : 0 ≤ β) (hx : stockOwnFixedPoint γh ζ γr η β x)
    (hrx : r0 ≤ stockOwnRef γh ζ γr η x) :
    NoDiscount.stockLogistic (β * min (r0 - stockUseAfter γr)
      (stockHoldAfter γh ζ γr η - stockUseAfter γr)) ≤ x := by
  set c : ℝ := min (r0 - stockUseAfter γr)
    (stockHoldAfter γh ζ γr η - stockUseAfter γr) with hc_def
  have hcpos : 0 < c := lt_min (by linarith) (by linarith)
  have hΔle : stockOwnDelta γh ζ γr η x ≤ -c := by
    rcases le_total (stockOwnRef γh ζ γr η x) (stockHoldAfter γh ζ γr η) with h2 | h2
    · have h1 : stockUseAfter γr ≤ stockOwnRef γh ζ γr η x := le_trans hr0.le hrx
      rw [stockOwnDelta_eq_of_between h1 h2]
      have hmin : c ≤ r0 - stockUseAfter γr := min_le_left _ _
      linarith
    · rw [stockOwnDelta_eq_of_ge hℓ.le h2]
      have hmin : c ≤ stockHoldAfter γh ζ γr η - stockUseAfter γr := min_le_right _ _
      linarith
  have hβΔ : β * stockOwnDelta γh ζ γr η x ≤ -(β * c) := by
    have h := mul_le_mul_of_nonneg_left hΔle hβ
    nlinarith
  have hxfix : x = 1 / (1 + Real.exp (β * stockOwnDelta γh ζ γr η x)) := by
    have h := hx
    unfold stockOwnFixedPoint at h
    rwa [stockOwnNext_eq_exp] at h
  unfold NoDiscount.stockLogistic
  rw [hxfix]
  have hden : 0 < 1 + Real.exp (β * stockOwnDelta γh ζ γr η x) := by positivity
  have hdenle : 1 + Real.exp (β * stockOwnDelta γh ζ γr η x) ≤
      1 + Real.exp (-(β * c)) := by
    have h := Real.exp_le_exp.mpr hβΔ
    linarith
  exact one_div_le_one_div_of_le hden hdenle

lemma stockOwnRef_half_le_of_ge_half
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    {x : ℝ} (hx1 : 1 / 2 ≤ x) (hx2 : x ≤ 1) :
    stockOwnRef γh ζ γr η (1 / 2) ≤ stockOwnRef γh ζ γr η x := by
  rcases eq_or_lt_of_le hx1 with h | h
  · rw [h]
  · exact (stockOwnRef_strictMonoOn hγh hθ hγr (by norm_num) ⟨by linarith, hx2⟩ h).le

/-- **Quantitative lower bound when the mixture `1/2` has own reference above the use
power.** Every fixed point satisfies `x ≥ logistic(β c)` with
`c = min (r(1/2) - ℓ_use) (ℓ_hold - ℓ_use) > 0`. -/
theorem stockOwnFixedPoint_ge_logistic
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (href : stockUseAfter γr < stockOwnRef γh ζ γr η (1 / 2))
    {β x : ℝ} (hβ : 0 ≤ β) (hx : stockOwnFixedPoint γh ζ γr η β x) :
    NoDiscount.stockLogistic (β * min (stockOwnRef γh ζ γr η (1 / 2) - stockUseAfter γr)
      (stockHoldAfter γh ζ γr η - stockUseAfter γr)) ≤ x := by
  have hℓ : stockUseAfter γr < stockHoldAfter γh ζ γr η :=
    stockHoldAfter_gt_stockUseAfter hγh hθ hγr.le
  have hxhalf := stockOwnFixedPoint_ge_half hγh hθ hγr.le hβ hx
  have hxle := (stockOwnFixedPoint_bounds hx).2.le
  exact stockOwnFixedPoint_ge_logistic_of_le hℓ href hβ hx
    (stockOwnRef_half_le_of_ge_half hγh hθ hγr hxhalf hxle)

/-- **All fixed points pass above `1 - ε` at large strength** when the own reference at
`1/2` is strictly above the use power. -/
theorem stockOwnFixedPoint_tendsto_one_of_ref_half_gt
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (href : stockUseAfter γr < stockOwnRef γh ζ γr η (1 / 2)) :
    ∀ ε > 0, ∃ B, ∀ β ≥ B, ∀ x,
      stockOwnFixedPoint γh ζ γr η β x → 1 - ε < x := by
  have hℓ : stockUseAfter γr < stockHoldAfter γh ζ γr η :=
    stockHoldAfter_gt_stockUseAfter hγh hθ hγr.le
  set c : ℝ := min (stockOwnRef γh ζ γr η (1 / 2) - stockUseAfter γr)
    (stockHoldAfter γh ζ γr η - stockUseAfter γr) with hc_def
  have hcpos : 0 < c := lt_min (by linarith) (by linarith)
  intro ε hε
  have htend : Tendsto (fun β : ℝ => NoDiscount.stockLogistic (β * c)) atTop (𝓝 1) :=
    NoDiscount.stockLogistic_mul_tendsto_one hcpos
  have hev : ∀ᶠ β : ℝ in atTop, 1 - ε < NoDiscount.stockLogistic (β * c) :=
    htend.eventually (Ioi_mem_nhds (by linarith : 1 - ε < (1 : ℝ)))
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max B 0, ?_⟩
  intro β hβ x hx
  have hβB : B ≤ β := le_trans (le_max_left _ _) hβ
  have hβ0 : 0 ≤ β := le_trans (le_max_right _ _) hβ
  have hlog : NoDiscount.stockLogistic (β * c) ≤ x :=
    stockOwnFixedPoint_ge_logistic (ζ := ζ) (η := η) hγh hθ hγr href hβ0 hx
  exact lt_of_lt_of_le (hB β hβB) hlog


/-! ## The degenerate regime `r(1) ≤ ℓ_use` -/


/-- If the own reference at `1` is at most the use continuation power, then the own
reference is at most the use power on all of `[0,1]`. -/
lemma stockOwnRef_le_useAfter_of_one_le
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (href : stockOwnRef γh ζ γr η 1 ≤ stockUseAfter γr)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    stockOwnRef γh ζ γr η x ≤ stockUseAfter γr := by
  rcases eq_or_lt_of_le hx1 with h | h
  · rwa [h]
  · exact le_trans (stockOwnRef_strictMonoOn hγh hθ hγr ⟨hx0, hx1⟩ (by norm_num) h).le href

/-- **Degenerate uniqueness**: when the own reference at the pure-hold loss is at most the
use continuation power, the own reference is at most the use power on `[0,1]`, the map is
identically `1/2` there, and `1/2` is the only fixed point for every strength. -/
theorem stockOwnFixedPoint_iff_half_of_ref_one_le
    (hγh : 0 < γh) (hθ : 0 < η / ζ) (hγr : 0 < γr)
    (href : stockOwnRef γh ζ γr η 1 ≤ stockUseAfter γr) (β x : ℝ) :
    stockOwnFixedPoint γh ζ γr η β x ↔ x = 1 / 2 := by
  have hℓ : stockUseAfter γr < stockHoldAfter γh ζ γr η :=
    stockHoldAfter_gt_stockUseAfter hγh hθ hγr.le
  constructor
  · intro hx
    have hb := stockOwnFixedPoint_bounds hx
    have hrle : stockOwnRef γh ζ γr η x ≤ stockUseAfter γr :=
      stockOwnRef_le_useAfter_of_one_le hγh hθ hγr href hb.1.le hb.2.le
    have hΔ0 : stockOwnDelta γh ζ γr η x = 0 := stockOwnDelta_eq_zero_of_le hℓ.le hrle
    have h := hx
    unfold stockOwnFixedPoint at h
    rw [stockOwnNext_eq_exp, hΔ0, mul_zero, Real.exp_zero] at h
    rw [h]
    norm_num
  · intro hx
    rw [hx]
    apply stockOwnFixedPoint_half hℓ.le
    have hr := stockOwnRef_le_useAfter_of_one_le hγh hθ hγr href (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num : (1 : ℝ) / 2 ≤ 1)
    exact hr

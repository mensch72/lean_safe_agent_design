import Trial.Power.Axioms.TwoRatesStockOwnIntermediateExample

/-!
# Signs between consecutive own-reference fixed points

A continuous function which has no zero on an open interval has one strict sign
there.  For the own-reference stock map this says that between consecutive fixed
points the map stays strictly on one side of the diagonal.  The sign is opposite
to that of `stockOwnPhi`.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.CrossingAnalysis

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.IntermediateRegime

/-- A continuous real function with no zero on `(a,b)` is either strictly negative
throughout that interval or strictly positive throughout it. -/
theorem sign_eq_neg_or_pos_of_continuousOn_of_ne_zero_on_Ioo
    {f : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn f (Set.Icc a b))
    (hne : ∀ x ∈ Set.Ioo a b, f x ≠ 0) :
    (∀ x ∈ Set.Ioo a b, f x < 0) ∨ (∀ x ∈ Set.Ioo a b, 0 < f x) := by
  by_cases hneg : ∃ x ∈ Set.Ioo a b, f x < 0
  · left
    obtain ⟨x, hx, hfx⟩ := hneg
    intro y hy
    by_contra hyneg
    have hfymem : y ∈ Set.Ioo a b := hy
    have hfy : 0 < f y := by
      rcases lt_trichotomy (f y) 0 with hfy | hfy | hfy
      · exact (hyneg hfy).elim
      · exact (hne y hy hfy).elim
      · exact hfy
    rcases lt_trichotomy x y with hxy | hxy | hyx
    · have hsub : Set.Icc x y ⊆ Set.Icc a b := by
        intro z hz
        constructor <;> linarith [hx.1, hx.2, hy.1, hy.2, hz.1, hz.2]
      obtain ⟨z, hz, hfz⟩ := intermediate_value_Ioo hxy.le (hcont.mono hsub)
        (show (0 : ℝ) ∈ Set.Ioo (f x) (f y) from ⟨hfx, hfy⟩)
      exact hne z (by constructor <;> linarith [hz.1, hz.2, hx.1, hy.2]) hfz
    · rw [← hxy] at hfy
      linarith
    · have hsub : Set.Icc y x ⊆ Set.Icc a b := by
        intro z hz
        constructor <;> linarith [hx.1, hx.2, hy.1, hy.2, hz.1, hz.2]
      obtain ⟨z, hz, hfz⟩ := intermediate_value_Ioo' hyx.le (hcont.mono hsub)
        (show (0 : ℝ) ∈ Set.Ioo (f x) (f y) from ⟨hfx, hfy⟩)
      exact hne z (by constructor <;> linarith [hz.1, hz.2, hy.1, hx.2]) hfz
  · right
    intro x hx
    rcases lt_trichotomy (f x) 0 with hfx | hfx | hfx
    · exact (hneg ⟨x, hx, hfx⟩).elim
    · exact (hne x hx hfx).elim
    · exact hfx

variable {γh ζ γr η β : ℝ}

/-- Negative `stockOwnPhi` is exactly the regime where the own-reference map lies
strictly above the diagonal. -/
theorem stockOwnPhi_neg_iff_lt_stockOwnNext {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    stockOwnPhi γh ζ γr η β x < 0 ↔
      x < stockOwnNext γh ζ γr η β x := by
  rw [stockOwnNext_eq_exp]
  let A : ℝ := β * stockOwnDelta γh ζ γr η x
  let R : ℝ := (1 - x) / x
  have hR : 0 < R := div_pos (by linarith) hx0
  have hden : 0 < 1 + Real.exp A := by positivity
  have hphi : A - Real.log R < 0 ↔ Real.exp A < R := by
    constructor
    · intro h
      have hlt : A < Real.log R := by linarith
      have he := (Real.exp_lt_exp).2 hlt
      rwa [Real.exp_log hR] at he
    · intro h
      rw [← Real.exp_log hR] at h
      have hlt := (Real.exp_lt_exp).1 h
      linarith
  have hnext : x < 1 / (1 + Real.exp A) ↔ Real.exp A < R := by
    rw [lt_div_iff₀ hden]
    dsimp [R]
    rw [lt_div_iff₀ hx0]
    constructor <;> intro h <;> nlinarith
  change A - Real.log R < 0 ↔ _
  exact hphi.trans hnext.symm

/-- Positive `stockOwnPhi` is exactly the regime where the own-reference map lies
strictly below the diagonal. -/
theorem stockOwnPhi_pos_iff_stockOwnNext_lt {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 < stockOwnPhi γh ζ γr η β x ↔
      stockOwnNext γh ζ γr η β x < x := by
  constructor
  · intro hpos
    rcases lt_trichotomy x (stockOwnNext γh ζ γr η β x) with h | h | h
    · have hneg := (stockOwnPhi_neg_iff_lt_stockOwnNext (γh := γh) (ζ := ζ)
        (γr := γr) (η := η) (β := β) hx0 hx1).2 h
      linarith
    · have hzero := (stockOwnFixedPoint_iff_phi (γh := γh) (ζ := ζ) (γr := γr)
        (η := η) (β := β) hx0 hx1).1 h
      linarith
    · exact h
  · intro hnext
    rcases lt_trichotomy (stockOwnPhi γh ζ γr η β x) 0 with hneg | hzero | hpos
    · have h := (stockOwnPhi_neg_iff_lt_stockOwnNext (γh := γh) (ζ := ζ)
        (γr := γr) (η := η) (β := β) hx0 hx1).1 hneg
      linarith
    · have hfix := (stockOwnFixedPoint_iff_phi (γh := γh) (ζ := ζ) (γr := γr)
        (η := η) (β := β) hx0 hx1).2 hzero
      exact (hnext.ne hfix.symm).elim
    · exact hpos

/-- Between two consecutive own-reference fixed points, the map is either strictly
above the diagonal throughout or strictly below it throughout. -/
theorem stockOwnNext_sign_between_consecutive_fixedPoints
    (hγh : 0 ≤ γh) (hγr : 0 ≤ γr) {a b : ℝ}
    (ha : 0 < a) (hb : b < 1) (_hab : a < b)
    (_hafix : stockOwnFixedPoint γh ζ γr η β a)
    (_hbfix : stockOwnFixedPoint γh ζ γr η β b)
    (hconsec : ∀ x ∈ Set.Ioo a b, ¬ stockOwnFixedPoint γh ζ γr η β x) :
    (∀ x ∈ Set.Ioo a b, x < stockOwnNext γh ζ γr η β x) ∨
      (∀ x ∈ Set.Ioo a b, stockOwnNext γh ζ γr η β x < x) := by
  have hcont : ContinuousOn (fun x => stockOwnPhi γh ζ γr η β x) (Set.Icc a b) :=
    stockOwnPhi_continuousOn hγh hγr ha hb
  have hne : ∀ x ∈ Set.Ioo a b, stockOwnPhi γh ζ γr η β x ≠ 0 := by
    intro x hx hzero
    apply hconsec x hx
    exact (stockOwnFixedPoint_iff_phi (by linarith [hx.1, ha])
      (by linarith [hx.2, hb])).2 hzero
  rcases sign_eq_neg_or_pos_of_continuousOn_of_ne_zero_on_Ioo hcont hne with h | h
  · left
    intro x hx
    exact (stockOwnPhi_neg_iff_lt_stockOwnNext (γh := γh) (ζ := ζ) (γr := γr)
      (η := η) (β := β) (by linarith [hx.1, ha]) (by linarith [hx.2, hb])).1 (h x hx)
  · right
    intro x hx
    exact (stockOwnPhi_pos_iff_stockOwnNext_lt (γh := γh) (ζ := ζ) (γr := γr)
      (η := η) (β := β) (by linarith [hx.1, ha]) (by linarith [hx.2, hb])).1 (h x hx)

/-- The explicit intermediate example has positive `φ` at `3/5`. -/
theorem stockOwnPhi_intermediate_example_three_fifths_pos :
    0 < stockOwnPhi 3 1 (9 / 5) 3 (2 * Real.log 2) (3 / 5) := by
  have hmiddle : stockHoldTailLoss 3 1 (9 / 5) 3 <
      stockOwnLoss 3 1 (9 / 5) 3 (3 / 5) ∧
      stockOwnLoss 3 1 (9 / 5) 3 (3 / 5) < stockUseTailLoss (9 / 5) := by
    rw [stockHoldTailLoss_intermediate_example, stockOwnLoss_intermediate_example,
      stockUseTailLoss_intermediate_example]
    norm_num
  apply ((stockOwnPhi_intermediate_example_sign_iff (x := (3 / 5 : ℝ))
    (by norm_num) (by norm_num) hmiddle).2).2
  norm_num [intermediateCubic]

/-- The explicit intermediate example has negative `φ` at `4/5`. -/
theorem stockOwnPhi_intermediate_example_four_fifths_neg :
    stockOwnPhi 3 1 (9 / 5) 3 (2 * Real.log 2) (4 / 5) < 0 := by
  have hmiddle : stockHoldTailLoss 3 1 (9 / 5) 3 <
      stockOwnLoss 3 1 (9 / 5) 3 (4 / 5) ∧
      stockOwnLoss 3 1 (9 / 5) 3 (4 / 5) < stockUseTailLoss (9 / 5) := by
    rw [stockHoldTailLoss_intermediate_example, stockOwnLoss_intermediate_example,
      stockUseTailLoss_intermediate_example]
    norm_num
  apply ((stockOwnPhi_intermediate_example_sign_iff (x := (4 / 5 : ℝ))
    (by norm_num) (by norm_num) hmiddle).1).2
  norm_num [intermediateCubic]

/-- In the exact three-fixed-point example, the own-reference map is strictly below
the diagonal between the first two consecutive roots and strictly above it between
the last two.  Thus the diagonal crossings alternate, rather than merely occurring
at isolated zeros of `stockOwnPhi`. -/
theorem stockOwnNext_alternates_between_three_intermediate_fixedPoints :
    ∃ x y z : ℝ,
      stockOwnFixedPoint 3 1 (9 / 5) 3 (2 * Real.log 2) x ∧
      stockOwnFixedPoint 3 1 (9 / 5) 3 (2 * Real.log 2) y ∧
      stockOwnFixedPoint 3 1 (9 / 5) 3 (2 * Real.log 2) z ∧
      1 / 2 < x ∧ x < 3 / 5 ∧ 3 / 5 < y ∧ y < 4 / 5 ∧ 4 / 5 < z ∧
      (∀ t ∈ Set.Ioo x y, ¬ stockOwnFixedPoint 3 1 (9 / 5) 3 (2 * Real.log 2) t) ∧
      (∀ t ∈ Set.Ioo y z, ¬ stockOwnFixedPoint 3 1 (9 / 5) 3 (2 * Real.log 2) t) ∧
      (∀ t ∈ Set.Ioo x y,
        stockOwnNext 3 1 (9 / 5) 3 (2 * Real.log 2) t < t) ∧
      (∀ t ∈ Set.Ioo y z,
        t < stockOwnNext 3 1 (9 / 5) 3 (2 * Real.log 2) t) := by
  obtain ⟨x, y, z, hx, hy, hz, hxhalf, hx35, h35y, hy45, h45z, hzp⟩ :=
    exists_three_stockOwnFixedPoint_intermediate_example
  have hxy : x < y := by linarith
  have hyz : y < z := by linarith
  have hxz : x < z := by linarith
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hp1 : SoftComparison.stockSoftBenchmark (2 * Real.log 2)
      (stockHoldAfter 3 1 (9 / 5) 3) (stockUseAfter (9 / 5)) < 1 :=
    SoftComparison.stockSoftBenchmark_lt_one _ _ _
  have hy1 : y < 1 := by linarith
  have hz1 : z < 1 := by linarith
  have hexact : ∀ w : ℝ,
      stockOwnFixedPoint 3 1 (9 / 5) 3 (2 * Real.log 2) w → w = x ∨ w = y ∨ w = z := by
    intro w hw
    have hxc := intermediateCubic_monic_eq_zero
      (intermediateCubic_eq_zero_of_stockOwnFixedPoint hx)
    have hyc := intermediateCubic_monic_eq_zero
      (intermediateCubic_eq_zero_of_stockOwnFixedPoint hy)
    have hzc := intermediateCubic_monic_eq_zero
      (intermediateCubic_eq_zero_of_stockOwnFixedPoint hz)
    have hwc := intermediateCubic_monic_eq_zero
      (intermediateCubic_eq_zero_of_stockOwnFixedPoint hw)
    exact eq_or_eq_or_eq_of_monic_cubic_roots hxc hyc hzc hwc
      (ne_of_lt hxy) (ne_of_lt hxz) (ne_of_lt hyz)
  have hconsecxy : ∀ t ∈ Set.Ioo x y,
      ¬ stockOwnFixedPoint 3 1 (9 / 5) 3 (2 * Real.log 2) t := by
    intro t ht hfix
    rcases hexact t hfix with rfl | rfl | rfl <;>
      simp only [Set.mem_Ioo] at ht <;> linarith
  have hconsecyz : ∀ t ∈ Set.Ioo y z,
      ¬ stockOwnFixedPoint 3 1 (9 / 5) 3 (2 * Real.log 2) t := by
    intro t ht hfix
    rcases hexact t hfix with rfl | rfl | rfl <;>
      simp only [Set.mem_Ioo] at ht <;> linarith
  have hsignxy := stockOwnNext_sign_between_consecutive_fixedPoints
    (γh := (3 : ℝ)) (ζ := (1 : ℝ)) (γr := (9 / 5 : ℝ)) (η := (3 : ℝ))
    (β := 2 * Real.log 2) (by norm_num) (by norm_num) hx0 hy1 hxy hx hy hconsecxy
  have hmxy : (3 / 5 : ℝ) ∈ Set.Ioo x y := ⟨hx35, h35y⟩
  have hnextxy : ∀ t ∈ Set.Ioo x y,
      stockOwnNext 3 1 (9 / 5) 3 (2 * Real.log 2) t < t := by
    rcases hsignxy with habove | hbelow
    · have hlt := habove (3 / 5) hmxy
      have hφneg := (stockOwnPhi_neg_iff_lt_stockOwnNext
        (γh := (3 : ℝ)) (ζ := (1 : ℝ)) (γr := (9 / 5 : ℝ)) (η := (3 : ℝ))
        (β := 2 * Real.log 2) (by norm_num) (by norm_num)).2 hlt
      linarith [stockOwnPhi_intermediate_example_three_fifths_pos]
    · exact hbelow
  have hsignyz := stockOwnNext_sign_between_consecutive_fixedPoints
    (γh := (3 : ℝ)) (ζ := (1 : ℝ)) (γr := (9 / 5 : ℝ)) (η := (3 : ℝ))
    (β := 2 * Real.log 2) (by norm_num) (by norm_num) hy0 hz1 hyz hy hz hconsecyz
  have hmyz : (4 / 5 : ℝ) ∈ Set.Ioo y z := ⟨hy45, h45z⟩
  have hnextyz : ∀ t ∈ Set.Ioo y z,
      t < stockOwnNext 3 1 (9 / 5) 3 (2 * Real.log 2) t := by
    rcases hsignyz with habove | hbelow
    · exact habove
    · have hlt := hbelow (4 / 5) hmyz
      have hφpos := (stockOwnPhi_pos_iff_stockOwnNext_lt
        (γh := (3 : ℝ)) (ζ := (1 : ℝ)) (γr := (9 / 5 : ℝ)) (η := (3 : ℝ))
        (β := 2 * Real.log 2) (by norm_num) (by norm_num)).2 hlt
      linarith [stockOwnPhi_intermediate_example_four_fifths_neg]
  exact ⟨x, y, z, hx, hy, hz, hxhalf, hx35, h35y, hy45, h45z,
    hconsecxy, hconsecyz, hnextxy, hnextyz⟩

end SafeAgents.StockChain.OwnFixedPoint.CrossingAnalysis

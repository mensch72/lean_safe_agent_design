import Trial.Power.Axioms.TwoRatesOptimalHorizonStatics
import Trial.Power.Axioms.TwoRatesCandidateStatics
import Trial.Power.Axioms.TwoRatesPlanStatics

/-!
# Discount endpoints and comparative statics of the canonical round optimum

On a fixed finite horizon the optimal ban is monotone in the discount and bounded
by `K - 1`.  It is therefore eventually constant at the unit-discount endpoint,
even when a crossing term vanishes there.  At zero discount the strict no-ban
threshold holds eventually.  These two observations transfer the fixed-candidate
boundary limits to the canonical optimal value itself.
-/

namespace SafeAgents.TwoRates

open Filter Set
open scoped Topology

/-- The limiting canonical ban length at unit discount on a fixed finite horizon. -/
noncomputable def roundOptimalBanLeftOne (K : ℕ) (a θ : ℝ) : ℕ :=
  sSup ((fun g : ℝ => roundOptimalBan K a g θ) '' Ioo 0 1)

/-- The finite-horizon optimal ban is eventually constant at unit discount. -/
theorem eventually_roundOptimalBan_eq_leftOne {K : ℕ} {a θ : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hθ : 0 < θ) :
    ∀ᶠ g : ℝ in nhdsWithin 1 (Iio 1),
      roundOptimalBan K a g θ = roundOptimalBanLeftOne K a θ := by
  let S : Set ℕ := (fun g : ℝ => roundOptimalBan K a g θ) '' Ioo 0 1
  have hSnonempty : S.Nonempty := by
    refine ⟨roundOptimalBan K a (1 / 2) θ, 1 / 2, ?_, rfl⟩
    constructor <;> norm_num
  have hSbdd : BddAbove S := by
    refine ⟨K - 1, ?_⟩
    rintro n ⟨g, hg, rfl⟩
    unfold roundOptimalBan
    exact min_le_right _ _
  have hsmem : sSup S ∈ S := Nat.sSup_mem hSnonempty hSbdd
  obtain ⟨g₀, hg₀, hg₀s⟩ := hsmem
  change roundOptimalBan K a g₀ θ = sSup S at hg₀s
  have hfinal : ∀ᶠ g : ℝ in nhdsWithin 1 (Iio 1),
      roundOptimalBan K a g θ = sSup S := by
    filter_upwards [Ioo_mem_nhdsLT hg₀.2] with g hg
    have hmono : roundOptimalBan K a g₀ θ ≤ roundOptimalBan K a g θ :=
      roundOptimalBan_mono_of_discount_le ha0 ha1 hg₀.1 hg.1.le hg.2 hθ
    have hle : roundOptimalBan K a g θ ≤ sSup S := by
      apply le_csSup hSbdd
      exact ⟨g, ⟨hg₀.1.trans hg.1, hg.2⟩, rfl⟩
    rw [hg₀s] at hmono
    exact le_antisymm hle hmono
  exact hfinal

/-- The limiting finite-horizon ban is itself a feasible ban length. -/
theorem roundOptimalBanLeftOne_lt {K : ℕ} {a θ : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hθ : 0 < θ) (hK : 1 ≤ K) :
    roundOptimalBanLeftOne K a θ < K := by
  have h := (eventually_roundOptimalBan_eq_leftOne (K := K) ha0 ha1 hθ).and
    (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨g, hgban, hg⟩ := h.exists
  rw [← hgban]
  exact (roundOptimalBan_spec ha0 ha1 hg.1 hg.2 hθ hK).1

/-- The strict no-ban threshold holds eventually at zero discount. -/
theorem eventually_round_noBan_threshold_zero {a θ : ℝ}
    (ha1 : a < 1) :
    ∀ᶠ g : ℝ in nhdsWithin 0 (Ioi 0), a + g * a ^ (θ + 1) < 1 := by
  have hlim : Tendsto (fun g : ℝ => a + g * a ^ (θ + 1))
      (nhdsWithin 0 (Ioi 0)) (nhds a) := by
    simpa using tendsto_const_nhds.add
      (tendsto_id_zero_right.mul_const (a ^ (θ + 1)))
  exact hlim.eventually_lt_const ha1

/-- At zero discount the canonical finite-horizon ban is eventually zero. -/
theorem eventually_roundOptimalBan_eq_zero {K : ℕ} {a θ : ℝ}
    (ha1 : a < 1) :
    ∀ᶠ g : ℝ in nhdsWithin 0 (Ioi 0), roundOptimalBan K a g θ = 0 := by
  filter_upwards [eventually_round_noBan_threshold_zero (a := a) (θ := θ) ha1]
    with g hg
  exact roundOptimalBan_eq_zero_of_threshold_lt hg

/-- Exact zero-discount limit of the canonical finite-horizon optimal loss. -/
theorem tendsto_roundOptimalLoss_zero {K : ℕ} {a θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hθ : 0 < θ) (hR : 0 < R)
    (hK : 0 < K) :
    Tendsto (fun g : ℝ => roundOptimalLoss K a g θ R)
      (nhdsWithin 0 (Ioi 0)) (nhds (R ^ (-θ))) := by
  apply (tendsto_roundLoss_roundCandV_zero ha0 ha1 hθ hR K hK).congr'
  filter_upwards [eventually_roundOptimalBan_eq_zero (K := K) (a := a) (θ := θ) ha1]
    with g hg
  have heq : roundOptimalLoss K a g θ R = roundLoss g θ K (roundCandV K a g θ R) := by
    unfold roundOptimalLoss roundOptimalPlan
    rw [hg, roundBanCandV_zero K a g θ R ha1]
  exact heq.symm

/-- Exact zero-discount limit of the canonical finite-horizon optimal power. -/
theorem tendsto_roundOptimalL_zero {K : ℕ} {a θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hθ : 0 < θ) (hR : 0 < R)
    (hK : 0 < K) :
    Tendsto (fun g : ℝ => roundOptimalL K a g θ R)
      (nhdsWithin 0 (Ioi 0)) (nhds (θ * Real.logb 2 R)) := by
  apply (tendsto_roundL_roundCandV_zero ha0 ha1 hθ hR K hK).congr'
  filter_upwards [eventually_roundOptimalBan_eq_zero (K := K) (a := a) (θ := θ) ha1]
    with g hg
  have heq : roundOptimalL K a g θ R = roundL g θ K (roundCandV K a g θ R) := by
    unfold roundOptimalL roundOptimalPlan
    rw [hg, roundBanCandV_zero K a g θ R ha1]
  exact heq.symm

/-- Exact unit-discount limit of the canonical finite-horizon optimal loss. -/
theorem tendsto_roundOptimalLoss_one {K : ℕ} {a θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K) :
    Tendsto (fun g : ℝ => roundOptimalLoss K a g θ R)
      (nhdsWithin 1 (Iio 1))
      (nhds (roundLoss 1 θ K
        (roundBanCandV K a 1 θ R (roundOptimalBanLeftOne K a θ)))) := by
  have hsK := roundOptimalBanLeftOne_lt (K := K) ha0 ha1 hθ hK
  apply (tendsto_roundLoss_roundBanCandV_one ha0 ha1 hθ hR K
    (roundOptimalBanLeftOne K a θ) hsK).congr'
  filter_upwards [eventually_roundOptimalBan_eq_leftOne (K := K) ha0 ha1 hθ] with g hg
  simp only [roundOptimalLoss, roundOptimalPlan, hg]

/-- Exact unit-discount limit of the canonical finite-horizon optimal power. -/
theorem tendsto_roundOptimalL_one {K : ℕ} {a θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K) :
    Tendsto (fun g : ℝ => roundOptimalL K a g θ R)
      (nhdsWithin 1 (Iio 1))
      (nhds (roundL 1 θ K
        (roundBanCandV K a 1 θ R (roundOptimalBanLeftOne K a θ)))) := by
  have hsK := roundOptimalBanLeftOne_lt (K := K) ha0 ha1 hθ hK
  apply (tendsto_roundL_roundBanCandV_one ha0 ha1 hθ hR K
    (roundOptimalBanLeftOne K a θ) hsK).congr'
  filter_upwards [eventually_roundOptimalBan_eq_leftOne (K := K) ha0 ha1 hθ] with g hg
  simp only [roundOptimalL, roundOptimalPlan, hg]

/-- At zero discount every fixed date of the canonical optimal plan converges to
the date-zero concentration profile. -/
theorem tendsto_roundOptimalPlan_zero_date {K : ℕ} {a θ R : ℝ}
    (ha1 : a < 1) (hθ : 0 < θ) (t : ℕ) :
    Tendsto (fun g : ℝ => roundOptimalPlan K a g θ R t)
      (nhdsWithin 0 (Ioi 0)) (nhds (if t < K ∧ t = 0 then R else 0)) := by
  apply (tendsto_roundCandV_zero (a := a) (θ := θ) (R := R) hθ K t).congr'
  filter_upwards [eventually_roundOptimalBan_eq_zero (K := K) (a := a) (θ := θ) ha1]
    with g hg
  have heq : roundOptimalPlan K a g θ R = roundCandV K a g θ R := by
    unfold roundOptimalPlan
    rw [hg, roundBanCandV_zero K a g θ R ha1]
  exact congrFun heq.symm t

/-- At unit discount every fixed date of the canonical optimal plan converges to
the fixed-ban candidate with the limiting ban length. -/
theorem tendsto_roundOptimalPlan_one_date {K : ℕ} {a θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hθ : 0 < θ) (t : ℕ) :
    Tendsto (fun g : ℝ => roundOptimalPlan K a g θ R t)
      (nhdsWithin 1 (Iio 1))
      (nhds (roundBanCandV K a 1 θ R (roundOptimalBanLeftOne K a θ) t)) := by
  let s := roundOptimalBanLeftOne K a θ
  have hfixed : Tendsto (fun g : ℝ => roundBanCandV K a g θ R s t)
      (nhdsWithin 1 (Iio 1)) (nhds (roundBanCandV K a 1 θ R s t)) := by
    simpa only [roundBanCandV, roundK_at_one, one_pow, mul_one] using
      (tendsto_roundBanCandV_one ha0 ha1 hθ K s t)
  apply hfixed.congr'
  filter_upwards [eventually_roundOptimalBan_eq_leftOne (K := K) ha0 ha1 hθ] with g hg
  rw [show s = roundOptimalBan K a g θ from hg.symm]
  rfl

/-- The canonical finite-horizon optimal loss strictly increases with discount. -/
theorem roundOptimalLoss_lt_of_discount_lt {K : ℕ} {a g h θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hgh : g < h) (hh1 : h < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 < K) :
    roundOptimalLoss K a g θ R < roundOptimalLoss K a h θ R := by
  have hg1 : g < 1 := hgh.trans hh1
  have hh0 : 0 < h := hg0.trans hgh
  have hV := roundOptimalPlan_leastLoss (K := K) (g := g)
    ha0 ha1 hg0 hg1 hθ hR (by omega)
  have hW := roundOptimalPlan_leastLoss (K := K) (g := h)
    ha0 ha1 hh0 hh1 hθ hR (by omega)
  exact roundLeastLoss_loss_lt_of_discount_lt hg0 hgh hK hV.2 hW.1

/-- The canonical finite-horizon optimal power strictly decreases with discount. -/
theorem roundOptimalL_lt_of_discount_lt {K : ℕ} {a g h θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hgh : g < h) (hh1 : h < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 < K) :
    roundOptimalL K a h θ R < roundOptimalL K a g θ R := by
  have hg1 : g < 1 := hgh.trans hh1
  have hh0 : 0 < h := hg0.trans hgh
  have hV := roundOptimalPlan_leastLoss (K := K) (g := g)
    ha0 ha1 hg0 hg1 hθ hR (by omega)
  have hW := roundOptimalPlan_leastLoss (K := K) (g := h)
    ha0 ha1 hh0 hh1 hθ hR (by omega)
  exact roundLeastLoss_roundL_lt_of_discount_lt hg0 hgh hK hV.1 hV.2 hW.1

/-- Raising the count discount strictly lowers the canonical finite optimal loss. -/
theorem roundOptimalLoss_lt_of_a_lt {K : ℕ} {a b g θ R : ℝ}
    (ha0 : 0 < a) (hab : a < b) (hb1 : b < 1)
    (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) (hR : 0 < R) (hK : 2 ≤ K) :
    roundOptimalLoss K b g θ R < roundOptimalLoss K a g θ R := by
  have ha1 : a < 1 := hab.trans hb1
  have hb0 : 0 < b := ha0.trans hab
  have hV := roundOptimalPlan_leastLoss (K := K) (a := a)
    ha0 ha1 hg0 hg1 hθ hR (by omega)
  have hW := roundOptimalPlan_leastLoss (K := K) (a := b)
    hb0 hb1 hg0 hg1 hθ hR (by omega)
  exact roundLeastLoss_loss_lt_of_a_lt ha0.le hab hθ hg0.le hK hV.1 hW.2

/-- Raising the count discount strictly raises the canonical finite optimal power. -/
theorem roundOptimalL_lt_of_a_lt {K : ℕ} {a b g θ R : ℝ}
    (ha0 : 0 < a) (hab : a < b) (hb1 : b < 1)
    (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) (hR : 0 < R) (hK : 2 ≤ K) :
    roundOptimalL K a g θ R < roundOptimalL K b g θ R := by
  have ha1 : a < 1 := hab.trans hb1
  have hb0 : 0 < b := ha0.trans hab
  have hV := roundOptimalPlan_leastLoss (K := K) (a := a)
    ha0 ha1 hg0 hg1 hθ hR (by omega)
  have hW := roundOptimalPlan_leastLoss (K := K) (a := b)
    hb0 hb1 hg0 hg1 hθ hR (by omega)
  exact roundLeastLoss_roundL_lt_of_a_lt ha0.le hab hθ hg0 hK hV.1 hW.1 hW.2

end SafeAgents.TwoRates

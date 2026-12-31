import Trial.Power.Axioms.PlanCumulativeStockStatics
import Trial.Power.Axioms.UniformDiscountStockTruncation

/-!
# Cross-tuple cumulative-use comparisons of canonical plans

The merged plan statics vary one coordinate at a time: stock `R` at fixed
horizon, or horizon at fixed stock, or discount at fixed stock.  Here we compare
two distinct tuples `(K, R)` and `(L, S)` simultaneously.  When the horizon is
longer (`K < L`) but the stock is no larger (`0 < S ≤ R`), the longer-horizon
plan uses weakly less at every common date and every common prefix, strictly
exactly when the prefix meets the shorter plan's active support.  The same
cross-tuple law holds for prefix truncation error, and the stock left unused
during the shorter horizon is strictly positive.
-/

namespace SafeAgents.TwoRates.CrossTupleCumulativeUse

open Finset

/-- Cross-tuple dated-use comparison: a longer horizon with no more stock uses
weakly less at every common date. -/
theorem roundUse_roundOptimalPlan_le_of_horizon_lt_of_stock_le
    {K L t : ℕ} {a g θ R S : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hS : 0 < S) (hSR : S ≤ R)
    (hK : 1 ≤ K) (ht : t < K) (hKL : K < L) :
    roundUse a (roundOptimalPlan L a g θ S) t ≤
      roundUse a (roundOptimalPlan K a g θ R) t := by
  have hL : 1 ≤ L := hK.trans hKL.le
  have hc0 : 0 ≤ S / R := div_nonneg hS.le hR.le
  have hc1 : S / R ≤ 1 := by
    rw [div_le_one hR]
    exact hSR
  have hSR' : (S / R) * R = S := div_mul_cancel₀ S hR.ne'
  have hscale : roundUse a (roundOptimalPlan L a g θ S) t =
      (S / R) * roundUse a (roundOptimalPlan L a g θ R) t := by
    calc
      roundUse a (roundOptimalPlan L a g θ S) t =
          roundUse a (roundOptimalPlan L a g θ ((S / R) * R)) t :=
        congrArg (fun x => roundUse a (roundOptimalPlan L a g θ x) t) hSR'.symm
      _ = (S / R) * roundUse a (roundOptimalPlan L a g θ R) t :=
        roundUse_roundOptimalPlan_scale L t a g θ R (S / R)
  have huL0 : 0 ≤ roundUse a (roundOptimalPlan L a g θ R) t :=
    roundUse_roundOptimalPlan_nonneg ha0 ha1 hg0 hg1 hθ hR hL (by omega)
  have hmul : (S / R) * roundUse a (roundOptimalPlan L a g θ R) t ≤
      1 * roundUse a (roundOptimalPlan L a g θ R) t :=
    mul_le_mul_of_nonneg_right hc1 huL0
  have hhor : roundUse a (roundOptimalPlan L a g θ R) t ≤
      roundUse a (roundOptimalPlan K a g θ R) t :=
    roundUse_roundOptimalPlan_le_of_horizon_lt
      (K := K) (L := L) (t := t) (a := a) (g := g) (θ := θ) (R := R)
      ha0 ha1 hg0 hg1 hθ hR hK ht hKL
  rw [hscale]
  exact le_trans hmul (by simpa using hhor)

/-- Exact strict cross-tuple dated-use comparison: strictness occurs exactly on
the shorter plan's active support. -/
theorem roundUse_roundOptimalPlan_lt_of_horizon_lt_of_stock_le_iff
    {K L t : ℕ} {a g θ R S : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hS : 0 < S) (hSR : S ≤ R)
    (hK : 1 ≤ K) (ht : t < K) (hKL : K < L) :
    roundUse a (roundOptimalPlan L a g θ S) t <
        roundUse a (roundOptimalPlan K a g θ R) t ↔
      roundOptimalBan K a g θ ≤ t := by
  have hL : 1 ≤ L := hK.trans hKL.le
  have htL : t < L := ht.trans hKL
  constructor
  · intro hlt
    by_contra hact
    have htban : t < roundOptimalBan K a g θ := by omega
    have hK0 := roundUse_roundOptimalPlan_eq_zero_of_lt
      (K := K) (t := t) ha0 ha1 hg0 hg1 hθ hR hK ht htban
    have hban_le : roundOptimalBan K a g θ ≤ roundOptimalBan L a g θ :=
      roundOptimalBan_mono_of_horizon_le (K := K) (L := L) a g θ hKL.le
    have htbanL : t < roundOptimalBan L a g θ := htban.trans_le hban_le
    have hL0 := roundUse_roundOptimalPlan_eq_zero_of_lt
      (K := L) (t := t) ha0 ha1 hg0 hg1 hθ hS hL htL htbanL
    exact (ne_of_lt hlt) (by rw [hK0, hL0])
  · intro hact
    have hKpos : 0 < roundUse a (roundOptimalPlan K a g θ R) t :=
      roundUse_roundOptimalPlan_pos_of_le ha0 ha1 hg0 hg1 hθ hR hK ht hact
    have hc0 : 0 ≤ S / R := div_nonneg hS.le hR.le
    have hc1 : S / R ≤ 1 := by
      rw [div_le_one hR]
      exact hSR
    have hSR' : (S / R) * R = S := div_mul_cancel₀ S hR.ne'
    have hscale : roundUse a (roundOptimalPlan L a g θ S) t =
        (S / R) * roundUse a (roundOptimalPlan L a g θ R) t := by
      calc
        roundUse a (roundOptimalPlan L a g θ S) t =
            roundUse a (roundOptimalPlan L a g θ ((S / R) * R)) t :=
          congrArg (fun x => roundUse a (roundOptimalPlan L a g θ x) t) hSR'.symm
        _ = (S / R) * roundUse a (roundOptimalPlan L a g θ R) t :=
          roundUse_roundOptimalPlan_scale L t a g θ R (S / R)
    have huL0 : 0 ≤ roundUse a (roundOptimalPlan L a g θ R) t :=
      roundUse_roundOptimalPlan_nonneg ha0 ha1 hg0 hg1 hθ hR hL htL
    have hhor : roundUse a (roundOptimalPlan L a g θ R) t ≤
        roundUse a (roundOptimalPlan K a g θ R) t :=
      roundUse_roundOptimalPlan_le_of_horizon_lt
        (K := K) (L := L) (t := t) (a := a) (g := g) (θ := θ) (R := R)
        ha0 ha1 hg0 hg1 hθ hR hK ht hKL
    rw [hscale]
    by_cases hcEq : S / R = 1
    · have hSR_eq : S = R := by
        calc
          S = (S / R) * R := by rw [hSR']
          _ = 1 * R := by rw [hcEq]
          _ = R := one_mul R
      rw [hSR_eq, div_self hR.ne', one_mul]
      exact roundUse_roundOptimalPlan_lt_of_horizon_lt
        (K := K) (L := L) (t := t) (a := a) (g := g) (θ := θ) (R := R)
        ha0 ha1 hg0 hg1 hθ hR hK ht hKL hact
    · have hcLt : S / R < 1 := lt_of_le_of_ne hc1 hcEq
      by_cases huLpos : 0 < roundUse a (roundOptimalPlan L a g θ R) t
      · have hmul : (S / R) * roundUse a (roundOptimalPlan L a g θ R) t <
            1 * roundUse a (roundOptimalPlan L a g θ R) t := by
          nlinarith [mul_pos (sub_pos.mpr hcLt) huLpos,
            mul_lt_mul_of_pos_right hcLt huLpos]
        exact lt_of_lt_of_le hmul (by simpa using hhor)
      · have huLzero : roundUse a (roundOptimalPlan L a g θ R) t = 0 :=
          le_antisymm (le_of_not_gt huLpos) huL0
        rw [huLzero, mul_zero]
        exact hKpos

/-- Cross-tuple prefix-use comparison: a longer horizon with no more stock uses
weakly less over every common prefix. -/
theorem roundPrefixUse_roundOptimalPlan_le_of_horizon_lt_of_stock_le
    {K L n : ℕ} {a g θ R S : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hS : 0 < S) (hSR : S ≤ R)
    (hK : 1 ≤ K) (hn : n ≤ K) (hKL : K < L) :
    roundPrefixUse a (roundOptimalPlan L a g θ S) n ≤
      roundPrefixUse a (roundOptimalPlan K a g θ R) n := by
  unfold roundPrefixUse
  apply Finset.sum_le_sum
  intro t ht
  have htK : t < K := (Finset.mem_range.mp ht).trans_le hn
  exact roundUse_roundOptimalPlan_le_of_horizon_lt_of_stock_le
    ha0 ha1 hg0 hg1 hθ hR hS hSR hK htK hKL

/-- Exact strict cross-tuple prefix-use comparison: strictness occurs exactly
when the prefix contains an active date of the shorter plan. -/
theorem roundPrefixUse_roundOptimalPlan_lt_of_horizon_lt_of_stock_le_iff
    {K L n : ℕ} {a g θ R S : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hS : 0 < S) (hSR : S ≤ R)
    (hK : 1 ≤ K) (hn : n ≤ K) (hKL : K < L) :
    roundPrefixUse a (roundOptimalPlan L a g θ S) n <
        roundPrefixUse a (roundOptimalPlan K a g θ R) n ↔
      roundOptimalBan K a g θ < n := by
  have hL : 1 ≤ L := hK.trans hKL.le
  constructor
  · intro hlt
    by_contra hban
    have hnban : n ≤ roundOptimalBan K a g θ := by omega
    have hK0 := roundPrefixUse_roundOptimalPlan_eq_zero_of_le_optimalBan
      (K := K) (n := n) ha0 ha1 hg0 hg1 hθ hR hK hn hnban
    have hban_le : roundOptimalBan K a g θ ≤ roundOptimalBan L a g θ :=
      roundOptimalBan_mono_of_horizon_le (K := K) (L := L) a g θ hKL.le
    have hnbanL : n ≤ roundOptimalBan L a g θ := hnban.trans hban_le
    have hL0 := roundPrefixUse_roundOptimalPlan_eq_zero_of_le_optimalBan
      (K := L) (n := n) ha0 ha1 hg0 hg1 hθ hS hL (hn.trans hKL.le) hnbanL
    exact (ne_of_lt hlt) (by rw [hK0, hL0])
  · intro hban
    unfold roundPrefixUse
    apply Finset.sum_lt_sum
    · intro t ht
      have htK : t < K := (Finset.mem_range.mp ht).trans_le hn
      exact roundUse_roundOptimalPlan_le_of_horizon_lt_of_stock_le
        ha0 ha1 hg0 hg1 hθ hR hS hSR hK htK hKL
    · refine ⟨roundOptimalBan K a g θ, Finset.mem_range.mpr hban, ?_⟩
      have htK : roundOptimalBan K a g θ < K := hban.trans_le hn
      exact (roundUse_roundOptimalPlan_lt_of_horizon_lt_of_stock_le_iff
        ha0 ha1 hg0 hg1 hθ hR hS hSR hK htK hKL).2 le_rfl

/-- Cross-tuple equality law for prefix use: equality holds exactly before the
shorter plan's ban. -/
theorem roundPrefixUse_roundOptimalPlan_eq_of_horizon_lt_of_stock_le_iff
    {K L n : ℕ} {a g θ R S : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hS : 0 < S) (hSR : S ≤ R)
    (hK : 1 ≤ K) (hn : n ≤ K) (hKL : K < L) :
    roundPrefixUse a (roundOptimalPlan L a g θ S) n =
        roundPrefixUse a (roundOptimalPlan K a g θ R) n ↔
      n ≤ roundOptimalBan K a g θ := by
  constructor
  · intro heq
    by_contra hban
    have hlt := (roundPrefixUse_roundOptimalPlan_lt_of_horizon_lt_of_stock_le_iff
      ha0 ha1 hg0 hg1 hθ hR hS hSR hK hn hKL).2 (by omega)
    exact (ne_of_lt hlt) heq
  · intro hnban
    have hK0 := roundPrefixUse_roundOptimalPlan_eq_zero_of_le_optimalBan
      (K := K) (n := n) ha0 ha1 hg0 hg1 hθ hR hK hn hnban
    have hL : 1 ≤ L := hK.trans hKL.le
    have hban_le : roundOptimalBan K a g θ ≤ roundOptimalBan L a g θ :=
      roundOptimalBan_mono_of_horizon_le (K := K) (L := L) a g θ hKL.le
    have hnbanL : n ≤ roundOptimalBan L a g θ := hnban.trans hban_le
    have hL0 := roundPrefixUse_roundOptimalPlan_eq_zero_of_le_optimalBan
      (K := L) (n := n) ha0 ha1 hg0 hg1 hθ hS hL (hn.trans hKL.le) hnbanL
    rw [hK0, hL0]

/-- During the shorter horizon a longer-horizon plan with no more stock still
uses strictly less than the whole of the larger stock. -/
theorem roundPrefixUse_roundOptimalPlan_lt_stock_of_horizon_lt_of_stock_le
    {K L : ℕ} {a g θ R S : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (_hR : 0 < R) (hS : 0 < S) (hSR : S ≤ R)
    (hK : 1 ≤ K) (hKL : K < L) :
    roundPrefixUse a (roundOptimalPlan L a g θ S) K < R := by
  have hlt : roundPrefixUse a (roundOptimalPlan L a g θ S) K < S :=
    roundPrefixUse_lt_stock_of_horizon_lt
      (K := K) (L := L) (a := a) (g := g) (θ := θ) (R := S)
      ha0 ha1 hg0 hg1 hθ hS hK hKL
  exact lt_of_lt_of_le hlt hSR

/-- Cross-tuple prefix truncation error is weakly decreasing when the horizon
grows and the stock does not. -/
theorem roundPrefixUseTruncationError_le_of_horizon_lt_of_stock_le
    {K L n : ℕ} {a g θ R S : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hS : 0 < S) (hSR : S ≤ R)
    (hK : 1 ≤ K) (hn : n ≤ K) (hKL : K < L) :
    roundPrefixUseTruncationError L n a g θ S ≤
      roundPrefixUseTruncationError K n a g θ R := by
  have hL : 1 ≤ L := hK.trans hKL.le
  have hc0 : 0 ≤ S / R := div_nonneg hS.le hR.le
  have hc1 : S / R ≤ 1 := by
    rw [div_le_one hR]
    exact hSR
  have hSR' : (S / R) * R = S := div_mul_cancel₀ S hR.ne'
  have hscale : roundPrefixUseTruncationError L n a g θ S =
      (S / R) * roundPrefixUseTruncationError L n a g θ R := by
    calc
      roundPrefixUseTruncationError L n a g θ S =
          roundPrefixUseTruncationError L n a g θ ((S / R) * R) :=
        congrArg (fun x => roundPrefixUseTruncationError L n a g θ x) hSR'.symm
      _ = (S / R) * roundPrefixUseTruncationError L n a g θ R :=
        roundPrefixUseTruncationError_scale L n a g θ R (S / R)
  have hEL0 : 0 ≤ roundPrefixUseTruncationError L n a g θ R :=
    roundPrefixUseTruncationError_nonneg ha0 ha1 hg0 hg1 hθ hR hL (hn.trans hKL.le)
  have hEL_le_EK : roundPrefixUseTruncationError L n a g θ R ≤
      roundPrefixUseTruncationError K n a g θ R :=
    roundPrefixUseTruncationError_le_of_horizon_lt
      (K := K) (L := L) (n := n) (a := a) (g := g) (θ := θ) (R := R)
      ha0 ha1 hg0 hg1 hθ hR hK hn hKL
  calc
    roundPrefixUseTruncationError L n a g θ S =
        (S / R) * roundPrefixUseTruncationError L n a g θ R := hscale
    _ ≤ 1 * roundPrefixUseTruncationError L n a g θ R :=
      mul_le_mul_of_nonneg_right hc1 hEL0
    _ = roundPrefixUseTruncationError L n a g θ R := one_mul _
    _ ≤ roundPrefixUseTruncationError K n a g θ R := hEL_le_EK

/-- Exact strict cross-tuple prefix-truncation-error comparison. -/
theorem roundPrefixUseTruncationError_lt_of_horizon_lt_of_stock_le_iff
    {K L n : ℕ} {a g θ R S : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hS : 0 < S) (hSR : S ≤ R)
    (hK : 1 ≤ K) (hn : n ≤ K) (hKL : K < L) :
    roundPrefixUseTruncationError L n a g θ S <
        roundPrefixUseTruncationError K n a g θ R ↔
      roundOptimalBan K a g θ < n := by
  have hL : 1 ≤ L := hK.trans hKL.le
  have hc0 : 0 ≤ S / R := div_nonneg hS.le hR.le
  have hc1 : S / R ≤ 1 := by
    rw [div_le_one hR]
    exact hSR
  have hSR' : (S / R) * R = S := div_mul_cancel₀ S hR.ne'
  have hscale : roundPrefixUseTruncationError L n a g θ S =
      (S / R) * roundPrefixUseTruncationError L n a g θ R := by
    calc
      roundPrefixUseTruncationError L n a g θ S =
          roundPrefixUseTruncationError L n a g θ ((S / R) * R) :=
        congrArg (fun x => roundPrefixUseTruncationError L n a g θ x) hSR'.symm
      _ = (S / R) * roundPrefixUseTruncationError L n a g θ R :=
        roundPrefixUseTruncationError_scale L n a g θ R (S / R)
  have hEL0 : 0 ≤ roundPrefixUseTruncationError L n a g θ R :=
    roundPrefixUseTruncationError_nonneg ha0 ha1 hg0 hg1 hθ hR hL (hn.trans hKL.le)
  have hEK0 : 0 ≤ roundPrefixUseTruncationError K n a g θ R :=
    roundPrefixUseTruncationError_nonneg ha0 ha1 hg0 hg1 hθ hR hK hn
  have hEL_le_EK : roundPrefixUseTruncationError L n a g θ R ≤
      roundPrefixUseTruncationError K n a g θ R :=
    roundPrefixUseTruncationError_le_of_horizon_lt
      (K := K) (L := L) (n := n) (a := a) (g := g) (θ := θ) (R := R)
      ha0 ha1 hg0 hg1 hθ hR hK hn hKL
  constructor
  · intro hlt
    by_contra hban
    have hnban : n ≤ roundOptimalBan K a g θ := by omega
    have hEKzero : roundPrefixUseTruncationError K n a g θ R = 0 := by
      apply le_antisymm _ hEK0
      by_contra hgt
      exact hban ((roundPrefixUseTruncationError_pos_iff
        ha0 ha1 hg0 hg1 hθ hR hK hn).mp (lt_of_not_ge hgt))
    rw [hscale] at hlt
    have hcEL : (S / R) * roundPrefixUseTruncationError L n a g θ R ≤
        roundPrefixUseTruncationError L n a g θ R := by
      calc
        (S / R) * roundPrefixUseTruncationError L n a g θ R ≤
            1 * roundPrefixUseTruncationError L n a g θ R :=
          mul_le_mul_of_nonneg_right hc1 hEL0
        _ = roundPrefixUseTruncationError L n a g θ R := one_mul _
    rw [hEKzero] at hlt
    have hcEL0 : 0 ≤ (S / R) * roundPrefixUseTruncationError L n a g θ R :=
      mul_nonneg hc0 hEL0
    linarith
  · intro hban
    have hEKpos : 0 < roundPrefixUseTruncationError K n a g θ R :=
      (roundPrefixUseTruncationError_pos_iff
        ha0 ha1 hg0 hg1 hθ hR hK hn).mpr hban
    have hELlt : roundPrefixUseTruncationError L n a g θ R <
        roundPrefixUseTruncationError K n a g θ R :=
      (roundPrefixUseTruncationError_lt_of_horizon_lt_iff
        (K := K) (L := L) (n := n) (a := a) (g := g) (θ := θ) (R := R)
        ha0 ha1 hg0 hg1 hθ hR hK hn hKL).mpr hban
    have hcpos : 0 < S / R := div_pos hS hR
    have hdiffpos : 0 < roundPrefixUseTruncationError K n a g θ R -
        roundPrefixUseTruncationError L n a g θ R := sub_pos.mpr hELlt
    have hsplit : roundPrefixUseTruncationError K n a g θ R -
        (S / R) * roundPrefixUseTruncationError L n a g θ R =
        (1 - S / R) * roundPrefixUseTruncationError K n a g θ R +
          (S / R) * (roundPrefixUseTruncationError K n a g θ R -
            roundPrefixUseTruncationError L n a g θ R) := by
      ring
    have hnonneg1 : 0 ≤ (1 - S / R) * roundPrefixUseTruncationError K n a g θ R :=
      mul_nonneg (sub_nonneg.mpr hc1) hEK0
    have hpos2 : 0 < (S / R) * (roundPrefixUseTruncationError K n a g θ R -
        roundPrefixUseTruncationError L n a g θ R) :=
      mul_pos hcpos hdiffpos
    have hposdiff : 0 < roundPrefixUseTruncationError K n a g θ R -
        (S / R) * roundPrefixUseTruncationError L n a g θ R := by
      rw [hsplit]
      exact add_pos_of_nonneg_of_pos hnonneg1 hpos2
    rw [hscale]
    linarith

/-- Cross-tuple equality law for prefix truncation error. -/
theorem roundPrefixUseTruncationError_eq_of_horizon_lt_of_stock_le_iff
    {K L n : ℕ} {a g θ R S : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hS : 0 < S) (hSR : S ≤ R)
    (hK : 1 ≤ K) (hn : n ≤ K) (hKL : K < L) :
    roundPrefixUseTruncationError L n a g θ S =
        roundPrefixUseTruncationError K n a g θ R ↔
      n ≤ roundOptimalBan K a g θ := by
  constructor
  · intro heq
    by_contra hban
    have hlt := (roundPrefixUseTruncationError_lt_of_horizon_lt_of_stock_le_iff
      ha0 ha1 hg0 hg1 hθ hR hS hSR hK hn hKL).2 (by omega)
    exact (ne_of_lt hlt) heq
  · intro hnban
    have hle := roundPrefixUseTruncationError_le_of_horizon_lt_of_stock_le
      (K := K) (L := L) (n := n) (a := a) (g := g) (θ := θ) (R := R) (S := S)
      ha0 ha1 hg0 hg1 hθ hR hS hSR hK hn hKL
    by_contra hne
    have hlt : roundPrefixUseTruncationError L n a g θ S <
        roundPrefixUseTruncationError K n a g θ R := lt_of_le_of_ne hle hne
    have hban := (roundPrefixUseTruncationError_lt_of_horizon_lt_of_stock_le_iff
      ha0 ha1 hg0 hg1 hθ hR hS hSR hK hn hKL).1 hlt
    omega

end SafeAgents.TwoRates.CrossTupleCumulativeUse

namespace SafeAgents.TwoRates.CrossThetaCumulativeUse

open Finset

theorem k_theta_one : roundK (1 / 16 : ℝ) 1 = 1 / 4 := by
  unfold roundK
  convert (Real.pow_rpow_inv_natCast (x := (1 / 4 : ℝ)) (n := 2)
    (by norm_num) (by norm_num)) using 1; norm_num

theorem k_theta_three : roundK (1 / 16 : ℝ) 3 = 1 / 2 := by
  unfold roundK
  convert (Real.pow_rpow_inv_natCast (x := (1 / 2 : ℝ)) (n := 4)
    (by norm_num) (by norm_num)) using 1; norm_num

theorem c0_theta_one : roundC0 (15 / 16 : ℝ) (1 / 16 : ℝ) 1 = 1 := by
  unfold roundC0
  norm_num

theorem c0_theta_three : roundC0 (15 / 16 : ℝ) (1 / 16 : ℝ) 3 = 1 := by
  unfold roundC0
  norm_num

theorem D_theta_one : roundD 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 1 = 69 / 64 := by
  unfold roundD
  rw [c0_theta_one, k_theta_one]
  norm_num [geomSum, Finset.sum_range_succ]

theorem D_theta_three : roundD 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 3 = 35 / 32 := by
  unfold roundD
  rw [c0_theta_three, k_theta_three]
  norm_num [geomSum, Finset.sum_range_succ]

theorem threshold_theta_one :
    (15 / 16 : ℝ) + (1 / 16 : ℝ) * (15 / 16 : ℝ) ^ ((1 : ℝ) + 1) < 1 := by
  norm_num [Real.rpow_two]

theorem threshold_theta_three :
    (15 / 16 : ℝ) + (1 / 16 : ℝ) * (15 / 16 : ℝ) ^ ((3 : ℝ) + 1) < 1 := by
  norm_num [Real.rpow_natCast]

theorem ban_theta_one : roundOptimalBan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 1 = 0 :=
  roundOptimalBan_eq_zero_of_threshold_lt threshold_theta_one

theorem ban_theta_three : roundOptimalBan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 3 = 0 :=
  roundOptimalBan_eq_zero_of_threshold_lt threshold_theta_three

theorem plan_theta_one :
    roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 1 1 =
      roundCandV 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 1 1 := by
  unfold roundOptimalPlan
  rw [ban_theta_one]
  exact roundBanCandV_zero 3 _ _ _ _ (by norm_num)

theorem plan_theta_three :
    roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 3 1 =
      roundCandV 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 3 1 := by
  unfold roundOptimalPlan
  rw [ban_theta_three]
  exact roundBanCandV_zero 3 _ _ _ _ (by norm_num)

theorem prefix_theta_one_one :
    roundPrefixUse (15 / 16 : ℝ)
      (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 1 1) 1 = 4 / 69 := by
  rw [plan_theta_one]
  norm_num [roundPrefixUse, Finset.sum_range_succ, roundUse, roundCandV,
    D_theta_one, c0_theta_one, k_theta_one]

theorem prefix_theta_one_two :
    roundPrefixUse (15 / 16 : ℝ)
      (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 1 1) 2 = 53 / 69 := by
  rw [plan_theta_one]
  norm_num [roundPrefixUse, Finset.sum_range_succ, roundUse, roundCandV,
    D_theta_one, c0_theta_one, k_theta_one]

theorem prefix_theta_one_three :
    roundPrefixUse (15 / 16 : ℝ)
      (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 1 1) 3 = 1 := by
  rw [plan_theta_one]
  norm_num [roundPrefixUse, Finset.sum_range_succ, roundUse, roundCandV,
    D_theta_one, c0_theta_one, k_theta_one]

theorem prefix_theta_three_one :
    roundPrefixUse (15 / 16 : ℝ)
      (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 3 1) 1 = 2 / 35 := by
  rw [plan_theta_three]
  norm_num [roundPrefixUse, Finset.sum_range_succ, roundUse, roundCandV,
    D_theta_three, c0_theta_three, k_theta_three]

theorem prefix_theta_three_two :
    roundPrefixUse (15 / 16 : ℝ)
      (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 3 1) 2 = 19 / 35 := by
  rw [plan_theta_three]
  norm_num [roundPrefixUse, Finset.sum_range_succ, roundUse, roundCandV,
    D_theta_three, c0_theta_three, k_theta_three]

theorem prefix_theta_three_three :
    roundPrefixUse (15 / 16 : ℝ)
      (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 3 1) 3 = 1 := by
  rw [plan_theta_three]
  norm_num [roundPrefixUse, Finset.sum_range_succ, roundUse, roundCandV,
    D_theta_three, c0_theta_three, k_theta_three]


/-- Exact stock scaling of the first prefix use at exponent one in the worked
three-round slice. -/
theorem prefix_theta_one_one_mul (R : ℝ) :
    roundPrefixUse (15 / 16 : ℝ)
      (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 1 R) 1 = (4 / 69) * R := by
  have h := roundPrefixUse_roundOptimalPlan_scale 3 1
    (15 / 16 : ℝ) (1 / 16 : ℝ) 1 1 R
  simp only [mul_one] at h
  rw [h, prefix_theta_one_one]
  ring

/-- Exact stock scaling of the second prefix use at exponent one. -/
theorem prefix_theta_one_two_mul (R : ℝ) :
    roundPrefixUse (15 / 16 : ℝ)
      (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 1 R) 2 = (53 / 69) * R := by
  have h := roundPrefixUse_roundOptimalPlan_scale 3 2
    (15 / 16 : ℝ) (1 / 16 : ℝ) 1 1 R
  simp only [mul_one] at h
  rw [h, prefix_theta_one_two]
  ring

/-- Exact stock scaling of the first prefix use at exponent three. -/
theorem prefix_theta_three_one_mul (R : ℝ) :
    roundPrefixUse (15 / 16 : ℝ)
      (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 3 R) 1 = (2 / 35) * R := by
  have h := roundPrefixUse_roundOptimalPlan_scale 3 1
    (15 / 16 : ℝ) (1 / 16 : ℝ) 3 1 R
  simp only [mul_one] at h
  rw [h, prefix_theta_three_one]
  ring

/-- Exact stock scaling of the second prefix use at exponent three. -/
theorem prefix_theta_three_two_mul (R : ℝ) :
    roundPrefixUse (15 / 16 : ℝ)
      (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 3 R) 2 = (19 / 35) * R := by
  have h := roundPrefixUse_roundOptimalPlan_scale 3 2
    (15 / 16 : ℝ) (1 / 16 : ℝ) 3 1 R
  simp only [mul_one] at h
  rw [h, prefix_theta_three_two]
  ring

/-- **Cross-tuple prefix comparison changing both stock and exponent.**  On the
worked three-round slice, the first prefix use at exponent three and stock `S`
is below that at exponent one and stock `R` exactly when `69 S < 70 R`. -/
theorem crossThetaStock_prefix_one_iff (R S : ℝ) :
    roundPrefixUse (15 / 16 : ℝ)
        (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 3 S) 1 <
      roundPrefixUse (15 / 16 : ℝ)
        (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 1 R) 1 ↔
      69 * S < 70 * R := by
  rw [prefix_theta_three_one_mul S, prefix_theta_one_one_mul R]
  constructor <;> intro h <;> nlinarith

/-- The analogous cross-tuple comparison for the second prefix use:
exponent three and stock `S` is below exponent one and stock `R` exactly when
`1311 S < 1855 R`. -/
theorem crossThetaStock_prefix_two_iff (R S : ℝ) :
    roundPrefixUse (15 / 16 : ℝ)
        (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 3 S) 2 <
      roundPrefixUse (15 / 16 : ℝ)
        (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 1 R) 2 ↔
      1311 * S < 1855 * R := by
  rw [prefix_theta_three_two_mul S, prefix_theta_one_two_mul R]
  constructor <;> intro h <;> nlinarith

/-- At unit stock the higher exponent uses less in both proper prefixes, but
doubling its stock reverses the first-prefix comparison. -/
theorem crossThetaStock_reversal :
    roundPrefixUse (15 / 16 : ℝ)
        (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 3 1) 1 <
      roundPrefixUse (15 / 16 : ℝ)
        (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 1 1) 1 ∧
    roundPrefixUse (15 / 16 : ℝ)
        (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 1 1) 1 <
      roundPrefixUse (15 / 16 : ℝ)
        (roundOptimalPlan 3 (15 / 16 : ℝ) (1 / 16 : ℝ) 3 2) 1 := by
  constructor
  · rw [prefix_theta_three_one_mul, prefix_theta_one_one_mul]
    norm_num
  · rw [prefix_theta_one_one_mul, prefix_theta_three_one_mul]
    norm_num

end SafeAgents.TwoRates.CrossThetaCumulativeUse

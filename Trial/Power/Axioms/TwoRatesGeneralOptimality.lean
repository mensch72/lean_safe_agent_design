import Trial.Power.Axioms.TwoRatesConvexity
import Trial.Power.Axioms.TwoRatesBanOptimality
import Trial.Power.Axioms.TwoRatesOptimalBan

/-!
# General marginal and exchange-bracket optimality conditions

This file lifts the optimality criteria for the explicit initial-ban candidate to an
arbitrary feasible round plan `RoundPlan K a R V`.

The cumulative marginal value `roundMarginal a g θ V t` is the dual variable of one
unit of use at date `t`.  A feasible plan with full stock use is least-loss exactly
when there is a nonnegative price `lam` bounding every cumulative marginal value and
attained wherever the plan uses stock (`RoundMarginalCertificate`).  Equivalently:

* the cumulative marginals are dominated by their value at any active date
  (`RoundMarginalDominance`), or
* every interval exchange-bracket sum starting at an active date is nonpositive and
  every interval sum ending at an active date is nonnegative
  (`RoundExchangeBalance`).

The price is pinned down by the plan itself: it equals `roundLoss / R`, and the
least-loss value is `lam * R`.  The proof of necessity uses uniqueness of the
least-loss plan and the certificate already established for the canonical
initial-ban optimum; sufficiency is the convex dual certificate
`roundLeastLoss_of_roundMarginal_le`.
-/

namespace SafeAgents
namespace TwoRates

open Finset

/-- A dual marginal certificate for a round plan: full stock use, and a nonnegative
price `lam` bounding all cumulative marginal values, with equality at every date
that uses stock. -/
def RoundMarginalCertificate (K : ℕ) (a R g θ : ℝ) (V : ℕ → ℝ) (lam : ℝ) : Prop :=
  roundTotalUse a K V = R ∧ 0 ≤ lam ∧
    (∀ t < K, roundMarginal a g θ V t ≤ lam) ∧
    (∀ t < K, 0 < roundUse a V t → roundMarginal a g θ V t = lam)

/-- Marginal dominance: at every active date, the cumulative marginal value is at
least as large as at every other date. -/
def RoundMarginalDominance (K : ℕ) (a g θ : ℝ) (V : ℕ → ℝ) : Prop :=
  ∀ s < K, 0 < roundUse a V s →
    ∀ t < K, roundMarginal a g θ V t ≤ roundMarginal a g θ V s

/-- Global exchange-bracket balance: from an active date every bracket sum to the
right is nonpositive, and every bracket sum coming from the left is nonnegative. -/
def RoundExchangeBalance (K : ℕ) (a g θ : ℝ) (V : ℕ → ℝ) : Prop :=
  ∀ s < K, 0 < roundUse a V s →
    (∀ t < K, t ≤ s →
      0 ≤ ∑ j ∈ Finset.Ico t s, roundBracket a g θ j V) ∧
    (∀ t < K, s ≤ t →
      ∑ j ∈ Finset.Ico s t, roundBracket a g θ j V ≤ 0)

/-- The cumulative marginal value is strictly positive at every date in the
horizon. -/
theorem roundMarginal_pos {K : ℕ} {a g θ : ℝ} {V : ℕ → ℝ}
    (ha0 : 0 < a) (hg0 : 0 < g) (hVpos : ∀ t < K, 0 < V t)
    {s : ℕ} (hsK : s < K) :
    0 < roundMarginal a g θ V s := by
  unfold roundMarginal
  apply Finset.sum_pos'
  · intro t ht
    have htK : t < K := by
      have hts : t < s + 1 := Finset.mem_range.mp ht
      omega
    exact (mul_pos (mul_pos (pow_pos hg0 t) (pow_pos ha0 (s - t)))
      (Real.rpow_pos_of_pos (hVpos t htK) _)).le
  · refine ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ s), ?_⟩
    have h0K : 0 < K := by omega
    exact mul_pos (mul_pos (pow_pos hg0 0) (pow_pos ha0 (s - 0)))
      (Real.rpow_pos_of_pos (hVpos 0 h0K) _)

/-- Telescoping of the cumulative marginal value in terms of exchange brackets. -/
theorem roundMarginal_sub_eq_sum_bracket {a g θ : ℝ} {V : ℕ → ℝ} {s t : ℕ}
    (hst : s ≤ t) :
    roundMarginal a g θ V t - roundMarginal a g θ V s =
      ∑ j ∈ Finset.Ico s t, roundBracket a g θ j V := by
  induction t, hst using Nat.le_induction with
  | base => simp
  | succ t hst ih =>
      rw [Finset.sum_Ico_succ_top hst, ← ih]
      have hB := roundBracket_eq_roundMarginal_sub a g θ V t
      linarith

/-- Dominance of cumulative marginals is equivalent to global bracket balance. -/
theorem roundMarginalDominance_iff_exchangeBalance {K : ℕ} {a g θ : ℝ} {V : ℕ → ℝ} :
    RoundMarginalDominance K a g θ V ↔ RoundExchangeBalance K a g θ V := by
  constructor
  · intro hdom s hsK huse
    constructor
    · intro t htK hts
      have hsub := roundMarginal_sub_eq_sum_bracket (a := a) (g := g) (θ := θ)
        (V := V) (s := t) (t := s) hts
      have hle := hdom s hsK huse t htK
      rw [← hsub]
      linarith
    · intro t htK hst
      have hsub := roundMarginal_sub_eq_sum_bracket (a := a) (g := g) (θ := θ)
        (V := V) (s := s) (t := t) hst
      have hle := hdom s hsK huse t htK
      rw [← hsub]
      linarith
  · intro hbal s hsK huse t htK
    by_cases hts : t ≤ s
    · have hnonneg := (hbal s hsK huse).1 t htK hts
      have hsub := roundMarginal_sub_eq_sum_bracket (a := a) (g := g) (θ := θ)
        (V := V) (s := t) (t := s) hts
      rw [← hsub] at hnonneg
      linarith
    · have hst : s ≤ t := by omega
      have hnonpos := (hbal s hsK huse).2 t htK hst
      have hsub := roundMarginal_sub_eq_sum_bracket (a := a) (g := g) (θ := θ)
        (V := V) (s := s) (t := t) hst
      rw [← hsub] at hnonpos
      linarith

/-- The canonical optimal ban candidate satisfies the marginal dual certificate. -/
theorem roundBanCandV_optimalBan_marginalCertificate {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K) :
    RoundMarginalCertificate K a R g θ
      (roundBanCandV K a g θ R (roundOptimalBan K a g θ))
      (roundMarginal a g θ
        (roundBanCandV K a g θ R (roundOptimalBan K a g θ))
        (roundOptimalBan K a g θ)) := by
  let s := roundOptimalBan K a g θ
  let V := roundBanCandV K a g θ R s
  obtain ⟨hsK, hDpre, hρ⟩ := roundOptimalBan_spec ha0 ha1 hg0 hg1 hθ hK
  have hVplan : RoundPlan K a R V :=
    roundBanCandV_plan ha0 ha1 hg0 hg1 hθ hR hsK hρ
  have hfull : roundTotalUse a K V = R :=
    roundBanCandV_totalUse (K := K) (a := a) (g := g) (θ := θ) (R := R)
      ha0 ha1 hg0 hR hsK
  have hlam0 : 0 ≤ roundMarginal a g θ V s :=
    (roundMarginal_pos (K := K) (a := a) (g := g) (θ := θ) (V := V)
      ha0 hg0 hVplan.2.1 hsK).le
  refine ⟨hfull, hlam0, ?_, ?_⟩
  · intro t htK
    by_cases hts : t ≤ s
    · have hmono := roundMarginal_le_of_bracket_nonneg (a := a) (g := g) (θ := θ)
        (V := V) (t := t) (s := s) hts (fun j _ hjs => ?_)
      · exact hmono
      · exact roundBracket_roundBanCandV_prefix (K := K) (a := a) (g := g)
          (θ := θ) (R := R) ha0 ha1 hg0 hθ hR hsK hjs (hDpre j hjs)
    · have hst : s ≤ t := by omega
      have htail := roundMarginal_roundBanCandV_tail (K := K) (a := a)
        (g := g) (θ := θ) (R := R) ha0 ha1 hg0 hθ hR hsK t hst htK
      rw [htail]
  · intro t htK huse
    by_cases hts : t < s
    · have hzero := roundUse_roundBanCandV_of_ban (K := K) (a := a) (g := g)
        (θ := θ) (R := R) (s := s) hsK hts
      rw [hzero] at huse
      exact (lt_irrefl 0 huse).elim
    · have hst : s ≤ t := by omega
      exact roundMarginal_roundBanCandV_tail (K := K) (a := a) (g := g)
        (θ := θ) (R := R) ha0 ha1 hg0 hθ hR hsK t hst htK

/-- Every least-loss plan admits a marginal dual certificate. -/
theorem roundMarginalCertificate_of_leastLoss {K : ℕ} {a R g θ : ℝ} {V : ℕ → ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K)
    (hV : RoundPlan K a R V)
    (hleast : ∀ W : ℕ → ℝ, RoundPlan K a R W →
      roundLoss g θ K V ≤ roundLoss g θ K W) :
    ∃ lam : ℝ, RoundMarginalCertificate K a R g θ V lam := by
  let s := roundOptimalBan K a g θ
  let Vc := roundBanCandV K a g θ R s
  have hcert := roundBanCandV_optimalBan_marginalCertificate
    (K := K) (a := a) (g := g) (θ := θ) (R := R)
    ha0 ha1 hg0 hg1 hθ hR hK
  have hEq : ∀ t ≤ K, Vc t = V t :=
    roundPlan_eq_roundBanCandV_optimalBan_of_leastLoss
      ha0 ha1 hg0 hg1 hθ hR hK hV hleast
  have hMarg : ∀ t < K, roundMarginal a g θ V t = roundMarginal a g θ Vc t := by
    intro t htK
    unfold roundMarginal
    apply Finset.sum_congr rfl
    intro j hj
    have hjle : j ≤ t := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hVj : V j = Vc j := (hEq j (by omega)).symm
    rw [hVj]
  have hUse : ∀ t < K, roundUse a V t = roundUse a Vc t := by
    intro t htK
    unfold roundUse
    have h1 : V t = Vc t := (hEq t (by omega)).symm
    have h2 : V (t + 1) = Vc (t + 1) := (hEq (t + 1) (by omega)).symm
    rw [h1, h2]
  have hTotal : roundTotalUse a K V = roundTotalUse a K Vc := by
    unfold roundTotalUse
    apply Finset.sum_congr rfl
    intro t ht
    have htK : t < K := Finset.mem_range.mp ht
    have h1 : V t = Vc t := (hEq t (by omega)).symm
    have h2 : V (t + 1) = Vc (t + 1) := (hEq (t + 1) (by omega)).symm
    rw [h1, h2]
  refine ⟨roundMarginal a g θ Vc s, ?_⟩
  rcases hcert with ⟨hfullC, hlam0, hleC, heqC⟩
  refine ⟨?_, hlam0, ?_, ?_⟩
  · rw [hTotal]
    exact hfullC
  · intro t htK
    rw [hMarg t htK]
    exact hleC t htK
  · intro t htK hpos
    rw [hMarg t htK]
    apply heqC t htK
    rw [← hUse t htK]
    exact hpos

/-- General marginal dual optimality criterion for an arbitrary feasible plan. -/
theorem roundPlan_leastLoss_iff_exists_marginalCertificate {K : ℕ} {a R g θ : ℝ}
    {V : ℕ → ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K)
    (hV : RoundPlan K a R V) :
    (∀ W : ℕ → ℝ, RoundPlan K a R W →
      roundLoss g θ K V ≤ roundLoss g θ K W) ↔
      ∃ lam : ℝ, RoundMarginalCertificate K a R g θ V lam := by
  constructor
  · intro hleast
    exact roundMarginalCertificate_of_leastLoss
      ha0 ha1 hg0 hg1 hθ hR hK hV hleast
  · rintro ⟨lam, hfull, hlam0, hle, heq⟩
    exact roundLeastLoss_of_roundMarginal_le hV hθ hg0 hlam0 hfull hle heq

/-- A full-use plan has a marginal certificate exactly when its cumulative
marginals are dominated by their value at every active date. -/
theorem roundMarginalCertificate_iff_dominance {K : ℕ} {a R g θ : ℝ} {V : ℕ → ℝ}
    (ha0 : 0 < a) (hg0 : 0 < g) (hR : 0 < R) (hV : RoundPlan K a R V) :
    (∃ lam : ℝ, RoundMarginalCertificate K a R g θ V lam) ↔
      roundTotalUse a K V = R ∧ RoundMarginalDominance K a g θ V := by
  constructor
  · rintro ⟨lam, hfull, _hlam0, hle, heq⟩
    refine ⟨hfull, ?_⟩
    intro s hsK huse t htK
    rw [heq s hsK huse]
    exact hle t htK
  · rintro ⟨hfull, hdom⟩
    have hex : ∃ s ∈ Finset.range K, 0 < roundUse a V s := by
      by_contra hnot
      push_neg at hnot
      have hzero : ∀ s ∈ Finset.range K, roundUse a V s = 0 := by
        intro s hs
        have hnonneg : 0 ≤ roundUse a V s :=
          sub_nonneg.mpr (hV.2.2.1 s (Finset.mem_range.mp hs))
        exact le_antisymm (hnot s hs) hnonneg
      have hsum0 : roundTotalUse a K V = 0 := by
        unfold roundTotalUse
        exact Finset.sum_eq_zero fun s hs => hzero s hs
      have hR0 : (0 : ℝ) = R := by rw [← hfull, hsum0]
      linarith
    obtain ⟨s, hsRange, hsPos⟩ := hex
    have hsK : s < K := Finset.mem_range.mp hsRange
    let lam := roundMarginal a g θ V s
    have hlam0 : 0 ≤ lam :=
      (roundMarginal_pos (K := K) (a := a) (g := g) (θ := θ) (V := V)
        ha0 hg0 hV.2.1 hsK).le
    refine ⟨lam, hfull, hlam0, ?_, ?_⟩
    · intro t htK
      exact hdom s hsK hsPos t htK
    · intro t htK huse
      exact le_antisymm (hdom s hsK hsPos t htK) (hdom t htK huse s hsK)

/-- Exact λ-free marginal dominance criterion for least loss. -/
theorem roundPlan_leastLoss_iff_marginalDominance {K : ℕ} {a R g θ : ℝ}
    {V : ℕ → ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K)
    (hV : RoundPlan K a R V) :
    (∀ W : ℕ → ℝ, RoundPlan K a R W →
      roundLoss g θ K V ≤ roundLoss g θ K W) ↔
      roundTotalUse a K V = R ∧ RoundMarginalDominance K a g θ V := by
  rw [roundPlan_leastLoss_iff_exists_marginalCertificate
    ha0 ha1 hg0 hg1 hθ hR hK hV]
  exact roundMarginalCertificate_iff_dominance ha0 hg0 hR hV

/-- Exact λ-free exchange-bracket criterion for least loss. -/
theorem roundPlan_leastLoss_iff_exchangeBalance {K : ℕ} {a R g θ : ℝ}
    {V : ℕ → ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K)
    (hV : RoundPlan K a R V) :
    (∀ W : ℕ → ℝ, RoundPlan K a R W →
      roundLoss g θ K V ≤ roundLoss g θ K W) ↔
      roundTotalUse a K V = R ∧ RoundExchangeBalance K a g θ V := by
  rw [roundPlan_leastLoss_iff_marginalDominance
    ha0 ha1 hg0 hg1 hθ hR hK hV]
  exact and_congr_right (fun _ => roundMarginalDominance_iff_exchangeBalance)

/-- The loss of a certified plan is the certificate price times the stock. -/
theorem roundMarginalCertificate_loss_eq {K : ℕ} {a R g θ : ℝ} {V : ℕ → ℝ}
    {lam : ℝ} (hV : RoundPlan K a R V)
    (hcert : RoundMarginalCertificate K a R g θ V lam) :
    roundLoss g θ K V = lam * R := by
  rcases hcert with ⟨hfull, _hlam0, _hle, heq⟩
  let Z : ℕ → ℝ := fun _ => 0
  have hw := roundWeightedUse_eq_weightedCounts (K := K) (a := a) (g := g) (θ := θ)
    (V := V) (W := Z) hV.1 rfl
  have hw' : (∑ s ∈ Finset.range K, roundMarginal a g θ V s * roundUse a V s) =
      ∑ t ∈ Finset.range K, g ^ t * V t ^ (-(θ + 1)) * V t := by
    simpa [roundUse, Z] using hw
  have hleft : (∑ s ∈ Finset.range K, roundMarginal a g θ V s * roundUse a V s) =
      lam * roundTotalUse a K V := by
    calc
      (∑ s ∈ Finset.range K, roundMarginal a g θ V s * roundUse a V s) =
          ∑ s ∈ Finset.range K, lam * roundUse a V s := by
        apply Finset.sum_congr rfl
        intro s hs
        have hsK := Finset.mem_range.mp hs
        by_cases hpos : 0 < roundUse a V s
        · rw [heq s hsK hpos]
        · have huse0 : roundUse a V s = 0 :=
            le_antisymm (le_of_not_gt hpos)
              (sub_nonneg.mpr (hV.2.2.1 s hsK))
          rw [huse0, mul_zero, mul_zero]
      _ = lam * roundTotalUse a K V := by
        unfold roundTotalUse
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s hs
        rfl
  have hright : (∑ t ∈ Finset.range K, g ^ t * V t ^ (-(θ + 1)) * V t) =
      roundLoss g θ K V := by
    unfold roundLoss
    apply Finset.sum_congr rfl
    intro t ht
    have htK := Finset.mem_range.mp ht
    have hpos : 0 < V t := hV.2.1 t htK
    have hpow : V t ^ (-(θ + 1)) * V t = V t ^ (-θ) := by
      have hadd := Real.rpow_add hpos (-(θ + 1)) 1
      have hexp : -(θ + 1) + 1 = -θ := by ring
      rw [hexp, Real.rpow_one] at hadd
      exact hadd.symm
    calc
      g ^ t * V t ^ (-(θ + 1)) * V t =
          g ^ t * (V t ^ (-(θ + 1)) * V t) := by ring
      _ = g ^ t * V t ^ (-θ) := by rw [hpow]
  calc
    roundLoss g θ K V =
        ∑ t ∈ Finset.range K, g ^ t * V t ^ (-(θ + 1)) * V t := hright.symm
    _ = ∑ s ∈ Finset.range K, roundMarginal a g θ V s * roundUse a V s := hw'.symm
    _ = lam * roundTotalUse a K V := hleft
    _ = lam * R := by rw [hfull]

/-- The loss of a least-loss plan is its active marginal value times the stock. -/
theorem roundMarginal_eq_loss_div_of_leastLoss {K : ℕ} {a R g θ : ℝ}
    {V : ℕ → ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K)
    (hV : RoundPlan K a R V)
    (hleast : ∀ W : ℕ → ℝ, RoundPlan K a R W →
      roundLoss g θ K V ≤ roundLoss g θ K W)
    {s : ℕ} (hsK : s < K) (huse : 0 < roundUse a V s) :
    roundMarginal a g θ V s = roundLoss g θ K V / R := by
  obtain ⟨lam, hcert⟩ := roundMarginalCertificate_of_leastLoss
    ha0 ha1 hg0 hg1 hθ hR hK hV hleast
  have hloss := roundMarginalCertificate_loss_eq hV hcert
  have hms : roundMarginal a g θ V s = lam := hcert.2.2.2 s hsK huse
  rw [hms, hloss]
  field_simp [hR.ne']

/-- Every cumulative marginal value of a least-loss plan is at most the optimal
loss divided by the stock. -/
theorem roundMarginal_le_loss_div_of_leastLoss {K : ℕ} {a R g θ : ℝ}
    {V : ℕ → ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K)
    (hV : RoundPlan K a R V)
    (hleast : ∀ W : ℕ → ℝ, RoundPlan K a R W →
      roundLoss g θ K V ≤ roundLoss g θ K W)
    {t : ℕ} (htK : t < K) :
    roundMarginal a g θ V t ≤ roundLoss g θ K V / R := by
  obtain ⟨lam, hcert⟩ := roundMarginalCertificate_of_leastLoss
    ha0 ha1 hg0 hg1 hθ hR hK hV hleast
  have hloss := roundMarginalCertificate_loss_eq hV hcert
  have hle : roundMarginal a g θ V t ≤ lam := hcert.2.2.1 t htK
  rw [hloss]
  have hdiv : lam * R / R = lam := by field_simp [hR.ne']
  rwa [hdiv]

/-- A λ-free optimum-price criterion: a feasible plan is least-loss exactly when it
uses the whole stock, its cumulative marginals are all at most `loss / R`, and
equality holds at every date that uses stock. -/
theorem roundPlan_leastLoss_iff_marginalRatio {K : ℕ} {a R g θ : ℝ}
    {V : ℕ → ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K)
    (hV : RoundPlan K a R V) :
    (∀ W : ℕ → ℝ, RoundPlan K a R W →
      roundLoss g θ K V ≤ roundLoss g θ K W) ↔
      roundTotalUse a K V = R ∧
        (∀ t < K, roundMarginal a g θ V t ≤ roundLoss g θ K V / R) ∧
        (∀ t < K, 0 < roundUse a V t →
          roundMarginal a g θ V t = roundLoss g θ K V / R) := by
  constructor
  · intro hleast
    refine ⟨roundTotalUse_eq_of_leastLoss hV hleast hθ hg0 hR (by omega), ?_, ?_⟩
    · intro t htK
      exact roundMarginal_le_loss_div_of_leastLoss
        ha0 ha1 hg0 hg1 hθ hR hK hV hleast htK
    · intro t htK huse
      exact roundMarginal_eq_loss_div_of_leastLoss
        ha0 ha1 hg0 hg1 hθ hR hK hV hleast htK huse
  · rintro ⟨hfull, hle, heq⟩
    have hlam0 : 0 ≤ roundLoss g θ K V / R := by
      have hlpos : 0 < roundLoss g θ K V := by
        unfold roundLoss
        apply Finset.sum_pos'
        · intro t ht
          have htK := Finset.mem_range.mp ht
          exact (mul_pos (pow_pos hg0 t)
            (Real.rpow_pos_of_pos (hV.2.1 t htK) (-θ))).le
        · refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
          exact mul_pos (pow_pos hg0 0)
            (Real.rpow_pos_of_pos (hV.2.1 0 (by omega)) (-θ))
      exact div_nonneg hlpos.le hR.le
    exact roundLeastLoss_of_roundMarginal_le hV hθ hg0 hlam0 hfull hle heq

end TwoRates
end SafeAgents

import Trial.Power.Axioms.TwoRatesConvexity

/-!
# Necessary and sufficient optimality conditions for the explicit ban candidate

For the two-rates finite-horizon stock, we complement the sufficient certificates in
`TwoRatesBanPlan.lean` with their converses for the explicit ban candidate
`roundBanCandV K a g θ R s`:

* `roundBanRho_lt_inv_of_roundBanD_neg`: a strictly negative crossing term
  `roundBanD a g θ s < 0` makes the first active ratio satisfy `a * roundBanRho a g θ s < 1`.
* `roundBanCandV_plan_iff`: feasibility of the explicit candidate is **equivalent** to
  `roundBanD a g θ s ≤ 0` at its first active date (whenever that date is not terminal).
* `roundBanCandV_leastLoss_iff`: the candidate is a plan and least-loss **iff** all crossing
  terms on its ban prefix are nonnegative and the first active step is nonnegative.
* `roundBracket_roundBanCandV_of_ban` and
  `roundBanCandV_leastLoss_iff_brackets`: equivalently, the prefix exchange brackets are
  nonnegative, the tail brackets vanish, and the first active use is nonnegative.
* `exists_roundPlan_lt_roundBanCandV_of_roundBanD_neg`: a negative crossing term anywhere in
  the ban prefix makes the candidate feasible but strictly suboptimal; another feasible plan
  has strictly smaller loss.
-/

namespace SafeAgents
namespace TwoRates

open Finset Filter

/-- A strictly negative crossing term makes the first active ratio strictly feasible. -/
theorem roundBanRho_lt_inv_of_roundBanD_neg {a g θ : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hθ : 0 < θ) {s : ℕ}
    (hD : roundBanD a g θ s < 0) :
    a * roundBanRho a g θ s < 1 := by
  let b := roundPeakB a g θ
  let H := roundPeakH a b s
  let rho := roundBanRho a g θ s
  have hb : 0 < b := roundPeakB_pos (θ := θ) ha0 hg0
  have hH : 0 < H := roundPeakH_pos ha0 hb s
  have hρ : 0 < rho := roundBanRho_pos (θ := θ) ha0 ha1 hg0 s
  have hdiff : roundPeakH a b (s + 1) - roundPeakH a b s = a ^ s * roundBanD a g θ s :=
    roundPeakH_succ_sub (g := g) (θ := θ) ha0 s
  have hltH : roundPeakH a b (s + 1) < roundPeakH a b s := by
    have hp : 0 < a ^ s := pow_pos ha0 s
    have : a ^ s * roundBanD a g θ s < 0 := mul_neg_of_pos_of_neg hp hD
    linarith
  have hle : a * rho ≤ 1 :=
    (roundBan_step_iff ha0 ha1 hg0 hθ s).2 (le_of_lt hltH)
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hq : 0 < θ + 1 := by linarith
  have hpow : (a * rho) ^ (θ + 1) = 1 := by rw [heq, Real.one_rpow]
  rw [Real.mul_rpow ha0.le hρ.le] at hpow
  have hρpow : rho ^ (θ + 1) =
      g * b ^ s / ((1 - a) * H) := roundBanRho_pow ha0 ha1 hg0 hθ s
  rw [hρpow] at hpow
  have hden : 0 < (1 - a) * H := mul_pos (by linarith) hH
  have hnum : b ^ (s + 1) = b ^ s * b := pow_succ b s
  have hfactor : a ^ (θ + 1) * (g * b ^ s) = b ^ (s + 1) := by
    rw [hnum]
    unfold b roundPeakB
    ring
  have hEq : b ^ (s + 1) / ((1 - a) * H) = 1 := by
    calc
      b ^ (s + 1) / ((1 - a) * H) =
          (a ^ (θ + 1) * (g * b ^ s)) / ((1 - a) * H) := by rw [hfactor]
      _ = a ^ (θ + 1) * (g * b ^ s / ((1 - a) * H)) := by ring
      _ = 1 := hpow
  have hnumEq : b ^ (s + 1) = (1 - a) * H := by
    have := (div_eq_one_iff_eq hden.ne').1 hEq
    linarith
  have hHsucc : roundPeakH a b (s + 1) = H := by
    dsimp [H]
    rw [roundPeakH_succ_a]
    nlinarith
  linarith

/-- Feasibility of the explicit candidate is equivalent to a nonpositive crossing term at
its first active date. -/
theorem roundBanCandV_plan_iff {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) {s : ℕ} (hsK : s < K) :
    RoundPlan K a R (roundBanCandV K a g θ R s) ↔
      (s + 1 < K → roundBanD a g θ s ≤ 0) := by
  constructor
  · intro hplan hs1
    have hstep := hplan.2.2.1 s hsK
    have hVs := roundBanCandV_at_s (K := K) (a := a) (g := g) (θ := θ) (R := R)
      (s := s) hsK
    have hVnext := roundBanCandV_of_tail (K := K) a g θ R s hs1 (by omega)
    rw [show s + 1 - s - 1 = 0 by omega, pow_zero, mul_one] at hVnext
    rw [hVs, hVnext] at hstep
    have hCpos : 0 < R / roundPeakD K a g θ s :=
      div_pos hR (roundPeakD_pos ha0 ha1 hg0 s)
    have hρle : a * roundBanRho a g θ s ≤ 1 := by
      have h' : (a * roundBanRho a g θ s) * (R / roundPeakD K a g θ s) ≤
          1 * (R / roundPeakD K a g θ s) := by
        nlinarith
      exact le_of_mul_le_mul_right h' hCpos
    have hHle : roundPeakH a (roundPeakB a g θ) (s + 1) ≤
        roundPeakH a (roundPeakB a g θ) s :=
      (roundBan_step_iff ha0 ha1 hg0 hθ s).1 hρle
    have hdiff := roundPeakH_succ_sub (g := g) (θ := θ) ha0 s
    have hp : 0 < a ^ s := pow_pos ha0 s
    have : a ^ s * roundBanD a g θ s ≤ 0 := by linarith
    exact nonpos_of_mul_nonpos_right this hp
  · intro hD
    refine roundBanCandV_plan (K := K) (a := a) (g := g) (θ := θ) (R := R)
      ha0 ha1 hg0 hg1 hθ hR hsK ?_
    intro hs1
    have hHle : roundPeakH a (roundPeakB a g θ) (s + 1) ≤
        roundPeakH a (roundPeakB a g θ) s := by
      have hsub := roundPeakH_succ_sub (a := a) (g := g) (θ := θ) ha0 s
      have hp : 0 < a ^ s := pow_pos ha0 s
      have : a ^ s * roundBanD a g θ s ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hp.le (hD hs1)
      linarith
    exact (roundBan_step_iff ha0 ha1 hg0 hθ s).2 hHle

/-- The explicit candidate uses nothing anywhere on its ban prefix. -/
theorem roundUse_roundBanCandV_of_ban {K : ℕ} {a g θ R : ℝ}
    {s t : ℕ} (hsK : s < K) (hts : t < s) :
    roundUse a (roundBanCandV K a g θ R s) t = 0 := by
  unfold roundUse
  have h1 := roundBanCandV_of_ban (K := K) a g θ R s (by omega) (le_of_lt hts)
  have h2 := roundBanCandV_of_ban (K := K) a g θ R s (by omega) (by omega : t + 1 ≤ s)
  rw [h1, h2]
  have hpow : a ^ (s - t) = a * a ^ (s - (t + 1)) := by
    rw [show s - t = (s - (t + 1)) + 1 by omega, pow_succ']
  rw [hpow]
  ring

/-- The exact exchange bracket of the candidate on its ban prefix. -/
theorem roundBracket_roundBanCandV_of_ban {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hθ : 0 < θ) (hR : 0 < R)
    {s : ℕ} (hsK : s < K) {t : ℕ} (hts : t < s) :
    roundBracket a g θ t (roundBanCandV K a g θ R s) =
      (a ^ s * (R / roundPeakD K a g θ s)) ^ (-(θ + 1)) *
        (a ^ t * roundBanD a g θ t) := by
  rw [roundBracket_eq_roundMarginal_sub]
  have h0 := roundMarginal_roundBanCandV_of_ban ha0 ha1 hg0 hθ hR hsK t (by omega)
  have h1 := roundMarginal_roundBanCandV_of_ban ha0 ha1 hg0 hθ hR hsK (t + 1) (by omega)
  rw [h1, h0, ← mul_sub, roundBanH_succ_sub ha0 t]

/-- The exact use at the first active date of the candidate. -/
theorem roundUse_roundBanCandV_at_s {K : ℕ} {a g θ R : ℝ}
    {s : ℕ} (hsK : s < K) (hs1 : s + 1 < K) :
    roundUse a (roundBanCandV K a g θ R s) s =
      (1 - a * roundBanRho a g θ s) * (R / roundPeakD K a g θ s) := by
  unfold roundUse
  have hVs := roundBanCandV_at_s (K := K) (a := a) (g := g) (θ := θ) (R := R)
    (s := s) hsK
  have hVnext := roundBanCandV_of_tail (K := K) a g θ R s hs1 (by omega)
  rw [show s + 1 - s - 1 = 0 by omega, pow_zero, mul_one] at hVnext
  rw [hVs, hVnext]
  ring

/-- Nonnegative use at the first active date is equivalent to a nonpositive crossing term. -/
theorem roundUse_roundBanCandV_at_s_nonneg_iff {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hθ : 0 < θ) (hR : 0 < R)
    {s : ℕ} (hsK : s < K) (hs1 : s + 1 < K) :
    0 ≤ roundUse a (roundBanCandV K a g θ R s) s ↔
      roundBanD a g θ s ≤ 0 := by
  rw [roundUse_roundBanCandV_at_s hsK hs1]
  have hCpos : 0 < R / roundPeakD K a g θ s :=
    div_pos hR (roundPeakD_pos ha0 ha1 hg0 s)
  constructor
  · intro h
    have hcomm : 0 ≤ (R / roundPeakD K a g θ s) * (1 - a * roundBanRho a g θ s) := by
      rw [mul_comm]
      exact h
    have h' : 0 ≤ 1 - a * roundBanRho a g θ s := nonneg_of_mul_nonneg_right hcomm hCpos
    have hρle : a * roundBanRho a g θ s ≤ 1 := by linarith
    have hHle := (roundBan_step_iff ha0 ha1 hg0 hθ s).1 hρle
    have hsub := roundPeakH_succ_sub (a := a) (g := g) (θ := θ) ha0 s
    have hp : 0 < a ^ s := pow_pos ha0 s
    have hmul : a ^ s * roundBanD a g θ s ≤ 0 := by linarith
    exact nonpos_of_mul_nonpos_right hmul hp
  · intro hD
    have hHle : roundPeakH a (roundPeakB a g θ) (s + 1) ≤
        roundPeakH a (roundPeakB a g θ) s := by
      have hsub := roundPeakH_succ_sub (a := a) (g := g) (θ := θ) ha0 s
      have hp : 0 < a ^ s := pow_pos ha0 s
      have : a ^ s * roundBanD a g θ s ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hp.le hD
      linarith
    have hρle := (roundBan_step_iff ha0 ha1 hg0 hθ s).2 hHle
    have h1 : 0 ≤ 1 - a * roundBanRho a g θ s := by linarith
    exact mul_nonneg h1 hCpos.le

/-- A strictly negative crossing term at the first active date makes the candidate use a
strictly positive amount there. -/
theorem roundUse_roundBanCandV_at_s_pos {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hθ : 0 < θ) (hR : 0 < R)
    {s : ℕ} (hsK : s < K) (hs1 : s + 1 < K)
    (hD : roundBanD a g θ s < 0) :
    0 < roundUse a (roundBanCandV K a g θ R s) s := by
  rw [roundUse_roundBanCandV_at_s hsK hs1]
  have hlt := roundBanRho_lt_inv_of_roundBanD_neg ha0 ha1 hg0 hθ hD
  have hCpos : 0 < R / roundPeakD K a g θ s :=
    div_pos hR (roundPeakD_pos ha0 ha1 hg0 s)
  exact mul_pos (by linarith) hCpos


/-- **Strict suboptimality from a negative ban-prefix bracket**: if some crossing term
`roundBanD a g θ t` on the ban prefix `t < s` is negative, then the explicit candidate with
ban length `s` is feasible (negativity persists to `s`) but another feasible plan has strictly
smaller loss. -/
theorem exists_roundPlan_lt_roundBanCandV_of_roundBanD_neg {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) {s : ℕ} (hsK : s < K)
    {t : ℕ} (hts : t < s) (hD : roundBanD a g θ t < 0) :
    ∃ W : ℕ → ℝ, RoundPlan K a R W ∧
      roundLoss g θ K W < roundLoss g θ K (roundBanCandV K a g θ R s) := by
  have hb0 : 0 < roundBanB a g θ := roundBanB_pos (a := a) (g := g) (θ := θ) ha0 hg0
  -- negativity is absorbing along the crossing sequence
  have key : ∀ n, t ≤ n → roundBanD a g θ n < 0 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact hD
    | succ n _ ih => exact roundBanD_succ_neg_of_neg ha1 hb0 ih
  have hDs : roundBanD a g θ s < 0 := key s (le_of_lt hts)
  -- the candidate with ban length `s` is feasible
  have hWplan : RoundPlan K a R (roundBanCandV K a g θ R s) :=
    (roundBanCandV_plan_iff ha0 ha1 hg0 hg1 hθ hR hsK).2 (fun _ => le_of_lt hDs)
  -- the first negative crossing index is at most `t`, hence strictly before `s`
  obtain ⟨s0, hs0neg, hs0min⟩ := exists_roundBanD_crossing ha0 ha1 hg0 hg1 hθ
  have hs0le : s0 ≤ t := by
    by_contra hnot
    have hlt : t < s0 := by omega
    have hnonneg := hs0min t hlt
    linarith
  have hs0s : s0 < s := by omega
  have hs0K : s0 < K := by omega
  have hs0next : s0 + 1 < K := by omega
  -- the candidate at the first crossing is least-loss
  have hDpre : ∀ j < s0, 0 ≤ roundBanD a g θ j := hs0min
  have hρ : s0 + 1 < K → a * roundBanRho a g θ s0 ≤ 1 := by
    intro _
    exact (roundBanRho_lt_inv_of_roundBanD_neg ha0 ha1 hg0 hθ hs0neg).le
  have hCand := roundBanCandV_leastLoss (K := K) (a := a) (g := g) (θ := θ) (R := R)
    ha0 ha1 hg0 hg1 hθ hR hs0K hρ hDpre
  -- the two candidates differ at a date in the horizon
  have hne : ∃ u < K, roundBanCandV K a g θ R s0 u ≠ roundBanCandV K a g θ R s u := by
    by_contra h
    push Not at h
    have huse_eq : roundUse a (roundBanCandV K a g θ R s0) s0 =
        roundUse a (roundBanCandV K a g θ R s) s0 := by
      unfold roundUse
      rw [h s0 hs0K, h (s0 + 1) hs0next]
    have hpos : 0 < roundUse a (roundBanCandV K a g θ R s0) s0 :=
      roundUse_roundBanCandV_at_s_pos ha0 ha1 hg0 hθ hR hs0K hs0next hs0neg
    have hzero : roundUse a (roundBanCandV K a g θ R s) s0 = 0 :=
      roundUse_roundBanCandV_of_ban hsK hs0s
    linarith
  have hltloss : roundLoss g θ K (roundBanCandV K a g θ R s0) <
      roundLoss g θ K (roundBanCandV K a g θ R s) :=
    (roundLeastLoss_lt_iff hCand.1 hWplan hCand.2 hθ hg0).2 hne
  exact ⟨roundBanCandV K a g θ R s0, hCand.1, hltloss⟩


/-- **Exact optimality criterion for the explicit ban candidate**: the candidate with ban
length `s` is a least-loss plan if and only if all earlier crossing terms are nonnegative and
the crossing term at the first active date is nonpositive. -/
theorem roundBanCandV_leastLoss_iff {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) {s : ℕ} (hsK : s < K) :
    (RoundPlan K a R (roundBanCandV K a g θ R s) ∧
      ∀ W : ℕ → ℝ, RoundPlan K a R W →
        roundLoss g θ K (roundBanCandV K a g θ R s) ≤ roundLoss g θ K W) ↔
      (∀ t < s, 0 ≤ roundBanD a g θ t) ∧
        (s + 1 < K → roundBanD a g θ s ≤ 0) := by
  constructor
  · intro h
    refine ⟨?_, (roundBanCandV_plan_iff ha0 ha1 hg0 hg1 hθ hR hsK).1 h.1⟩
    intro t hts
    by_contra hneg
    have hlt : roundBanD a g θ t < 0 := lt_of_not_ge hneg
    obtain ⟨W, hWplan, hWlt⟩ :=
      exists_roundPlan_lt_roundBanCandV_of_roundBanD_neg ha0 ha1 hg0 hg1 hθ hR hsK hts hlt
    have hle := h.2 W hWplan
    linarith
  · intro h
    have hplan := (roundBanCandV_plan_iff ha0 ha1 hg0 hg1 hθ hR hsK).2 h.2
    have hρ : s + 1 < K → a * roundBanRho a g θ s ≤ 1 := by
      intro hs1
      have hDle := h.2 hs1
      have hHle : roundPeakH a (roundPeakB a g θ) (s + 1) ≤
          roundPeakH a (roundPeakB a g θ) s := by
        have hsub := roundPeakH_succ_sub (a := a) (g := g) (θ := θ) ha0 s
        have hp : 0 < a ^ s := pow_pos ha0 s
        have : a ^ s * roundBanD a g θ s ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hp.le hDle
        linarith
      exact (roundBan_step_iff ha0 ha1 hg0 hθ s).2 hHle
    have hleast := (roundBanCandV_leastLoss (K := K) (a := a) (g := g) (θ := θ)
      (R := R) ha0 ha1 hg0 hg1 hθ hR hsK hρ h.1).2
    exact ⟨hplan, hleast⟩

/-- **Optimality criterion in exchange-bracket form**: the explicit candidate is least-loss
iff its brackets are nonnegative on the ban prefix, vanish on the active tail, and its first
active use is nonnegative. -/
theorem roundBanCandV_leastLoss_iff_brackets {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hR : 0 < R) {s : ℕ} (hsK : s < K) :
    (RoundPlan K a R (roundBanCandV K a g θ R s) ∧
      ∀ W : ℕ → ℝ, RoundPlan K a R W →
        roundLoss g θ K (roundBanCandV K a g θ R s) ≤ roundLoss g θ K W) ↔
      (∀ t < s, 0 ≤ roundBracket a g θ t (roundBanCandV K a g θ R s)) ∧
        (∀ t, s ≤ t → t + 1 < K →
          roundBracket a g θ t (roundBanCandV K a g θ R s) = 0) ∧
        (s + 1 < K → 0 ≤ roundUse a (roundBanCandV K a g θ R s) s) := by
  let V := roundBanCandV K a g θ R s
  have hCpos : 0 < R / roundPeakD K a g θ s :=
    div_pos hR (roundPeakD_pos ha0 ha1 hg0 s)
  have hfacpos : 0 < (a ^ s * (R / roundPeakD K a g θ s)) ^ (-(θ + 1)) :=
    Real.rpow_pos_of_pos (mul_pos (pow_pos ha0 s) hCpos) _
  have hpref : (∀ t < s, 0 ≤ roundBracket a g θ t V) ↔
      ∀ t < s, 0 ≤ roundBanD a g θ t := by
    constructor
    · intro h t hts
      have hb := h t hts
      rw [roundBracket_roundBanCandV_of_ban ha0 ha1 hg0 hθ hR hsK hts] at hb
      have hcomm : 0 ≤ (a ^ s * (R / roundPeakD K a g θ s)) ^ (-(θ + 1)) *
          (a ^ t * roundBanD a g θ t) := hb
      have h1 : 0 ≤ a ^ t * roundBanD a g θ t :=
        nonneg_of_mul_nonneg_right hcomm hfacpos
      exact nonneg_of_mul_nonneg_right h1 (pow_pos ha0 t)
    · intro h t hts
      rw [roundBracket_roundBanCandV_of_ban ha0 ha1 hg0 hθ hR hsK hts]
      exact mul_nonneg hfacpos.le (mul_nonneg (pow_nonneg ha0.le t) (h t hts))
  have htail : ∀ t, s ≤ t → t + 1 < K → roundBracket a g θ t V = 0 :=
    fun t hst ht1 => roundBracket_roundBanCandV_tail ha0 ha1 hg0 hθ hR hsK hst ht1
  have huse : (s + 1 < K → 0 ≤ roundUse a V s) ↔
      (s + 1 < K → roundBanD a g θ s ≤ 0) := by
    constructor
    · intro h hs1
      exact (roundUse_roundBanCandV_at_s_nonneg_iff ha0 ha1 hg0 hθ hR hsK hs1).1 (h hs1)
    · intro h hs1
      exact (roundUse_roundBanCandV_at_s_nonneg_iff ha0 ha1 hg0 hθ hR hsK hs1).2 (h hs1)
  constructor
  · intro h
    have hiff := (roundBanCandV_leastLoss_iff ha0 ha1 hg0 hg1 hθ hR hsK).1 h
    exact ⟨hpref.2 hiff.1, htail, huse.2 hiff.2⟩
  · intro h
    exact (roundBanCandV_leastLoss_iff ha0 ha1 hg0 hg1 hθ hR hsK).2
      ⟨hpref.1 h.1, huse.1 h.2.2⟩


end TwoRates
end SafeAgents

import Trial.Rules.RoughBothLeast
import Trial.Rules.RoughGrowsLeast

/-!
# Comparing `powerSharp` with the coupled `ruleP` bound

`near_power` bounds the error of the power by `powerSharp`, which uses the uncoupled bound
`sharp` for the long-term level at every step.  The coupled recursion `ruleP`, `ruleL` from
`RoughBoth.lean` is a bound under exactly the same hypotheses (`near_both`), and
`bothBounds_iff` shows that it is the least bound for the tree examples.  Here we compare the
two explicitly.

The main results are:

* `ruleP_eq_sum`: `ruleP` is the same sum as `powerSharp`, with `ruleL` in place of `sharp`.
* `ruleP_le_powerSharp`: `ruleP` is nowhere above `powerSharp`.
* `ruleL_one_lt_sharp_one`: for `β > 0` and `ε > 0`, the two bounds already differ at one
  move.
* `ruleP_lt_powerSharp`: hence `ruleP < powerSharp` for every horizon `n ≥ 2`.
* `powerBoundsAll_iff`: for positive metric parameters, a sequence `F` bounds the power error
  in all `Near` pairs if and only if it majorises `ruleP`.
* `powerSharp_not_least`: consequently `powerSharp` is not the least bound when `ε > 0`.
-/

namespace SafeAgents
namespace Rough
namespace PowerSharpCompare

open Finset Hierarchy Constrained

/-- `ruleP` written as the same explicit sum as `powerSharp`, but with the coupled `ruleL`
instead of `sharp`. -/
theorem ruleP_eq_sum (m : MetricPar) (ε ε₀ : ℝ) (n : ℕ) :
    ruleP m ε ε₀ n =
      ε₀ + ∑ k ∈ range n, (ε + 2 * (m.β * (ruleL m ε ε₀ k + ε / m.η))) := by
  induction n with
  | zero => simp [ruleP, ruleBounds]
  | succ n ih =>
      rw [ruleP_succ, ih, sum_range_succ]
      unfold shiftOf
      ring

/-- The coupled bound `ruleP` is nowhere above `powerSharp`. -/
theorem ruleP_le_powerSharp {m : MetricPar} (hβ : 0 ≤ m.β) (hη : 0 < m.η)
    {ε ε₀ : ℝ} (hε : 0 ≤ ε) (h0 : 0 ≤ ε₀) (n : ℕ) :
    ruleP m ε ε₀ n ≤ powerSharp m ε ε₀ n := by
  rw [ruleP_eq_sum, powerSharp]
  have hsum : ∑ k ∈ range n, (ε + 2 * (m.β * (ruleL m ε ε₀ k + ε / m.η))) ≤
      ∑ k ∈ range n, (ε + 2 * (m.β * (sharp m ε ε₀ k + ε / m.η))) := by
    refine sum_le_sum fun k _ => ?_
    have hL : ruleL m ε ε₀ k ≤ sharp m ε ε₀ k :=
      (rule_le_sharp hβ hη hε h0 k).2
    have h1 : m.β * (ruleL m ε ε₀ k + ε / m.η) ≤
        m.β * (sharp m ε ε₀ k + ε / m.η) :=
      mul_le_mul_of_nonneg_left (by linarith) hβ
    linarith
  linarith

/-- For positive `β` and positive `ε`, the long-term bound `ruleL` is already strictly below
`sharp` after one move. -/
theorem ruleL_one_lt_sharp_one {m : MetricPar} (hη : 0 < m.η) (hβ : 0 < m.β)
    {ε ε₀ : ℝ} (hε : 0 < ε) (h0 : 0 ≤ ε₀) :
    ruleL m ε ε₀ 1 < sharp m ε ε₀ 1 := by
  set μ := max 1 (1 / m.η) with hμ
  have hμη : 1 / m.η ≤ μ := le_max_right _ _
  set x := 2 * (m.β * (ε₀ + ε / m.η)) with hx
  have hx0 : 0 ≤ x := by
    rw [hx]
    positivity
  have hxdiv : x / m.η ≤ x * μ := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hμη hx0
  have hmax : ruleL m ε ε₀ 1 =
      max (ε₀ + ε + x * μ) (ε₀ + x / m.η) + ε / m.η := by
    simp [ruleL, ruleBounds, shiftOf, hx, hμ]
  have hchoose : max (ε₀ + ε + x * μ) (ε₀ + x / m.η) = ε₀ + ε + x * μ := by
    exact max_eq_left (by linarith)
  have hsharp : sharp m ε ε₀ 1 = (1 + 2 * m.β * μ) * (ε₀ + (1 + 1 / m.η) * ε) := by
    simp [sharp, pace, hμ]
  have hdiff : sharp m ε ε₀ 1 - ruleL m ε ε₀ 1 = 2 * m.β * μ * ε := by
    rw [hsharp, hmax, hchoose, hx]
    ring
  have hpos : 0 < 2 * m.β * μ * ε := by
    have hμ1 : 0 < μ := zero_lt_one.trans_le (le_max_left _ _)
    positivity
  linarith

/-- For positive `β` and `ε > 0`, `ruleP` is strictly sharper than `powerSharp` from horizon
two on. -/
theorem ruleP_lt_powerSharp {m : MetricPar} (hη : 0 < m.η) (hβ : 0 < m.β)
    {ε ε₀ : ℝ} (hε : 0 < ε) (h0 : 0 ≤ ε₀) {n : ℕ} (hn : 2 ≤ n) :
    ruleP m ε ε₀ n < powerSharp m ε ε₀ n := by
  rw [ruleP_eq_sum, powerSharp]
  have hle : ∀ k ∈ range n,
      ε + 2 * (m.β * (ruleL m ε ε₀ k + ε / m.η)) ≤
        ε + 2 * (m.β * (sharp m ε ε₀ k + ε / m.η)) := by
    intro k _
    have hL : ruleL m ε ε₀ k ≤ sharp m ε ε₀ k :=
      (rule_le_sharp hβ.le hη hε.le h0 k).2
    have h1 : m.β * (ruleL m ε ε₀ k + ε / m.η) ≤
        m.β * (sharp m ε ε₀ k + ε / m.η) :=
      mul_le_mul_of_nonneg_left (by linarith) hβ.le
    linarith
  have hlt : ε + 2 * (m.β * (ruleL m ε ε₀ 1 + ε / m.η)) <
      ε + 2 * (m.β * (sharp m ε ε₀ 1 + ε / m.η)) := by
    have h1 : ruleL m ε ε₀ 1 + ε / m.η < sharp m ε ε₀ 1 + ε / m.η := by
      linarith [ruleL_one_lt_sharp_one hη hβ hε h0]
    have h2 : m.β * (ruleL m ε ε₀ 1 + ε / m.η) <
        m.β * (sharp m ε ε₀ 1 + ε / m.η) :=
      mul_lt_mul_of_pos_left h1 hβ
    linarith
  have hmem : (1 : ℕ) ∈ range n := mem_range.2 (by omega)
  have hsum := sum_lt_sum hle ⟨1, hmem, hlt⟩
  linarith

/-- A sequence `F` bounds the power error in every `Near` pair (with any finite nonempty set
of humans, any models and states) iff it majorises `ruleP`.  This is the power-only form of
`bothBounds_iff`, with `near_both` giving the upper bound and `both_grow` the lower bound. -/
def PowerBoundsAll (m : MetricPar) (ε ε₀ : ℝ) (F : ℕ → ℝ) : Prop :=
  ∀ (H A Ar ι : Type) (St : ι → Type) [Fintype H] [Nonempty H]
    (N N' : OpenHier H A Ar ι St),
    N.par = m → Near N N' ε ε₀ → N.Ok → N'.Ok → N.Sound → N'.Sound →
    (∀ s, Upto (m.η * ε₀) (N.edgeVL s) (N'.edgeVL s)) →
    ∀ p p', N.Consistent p → N'.Consistent p' → ∀ s,
      |N.P p s - N'.P p' s| ≤ F (N.base.rank s)

/-- **The least power bound with chances and times wrong**: for positive metric parameters,
`F` bounds the power error over all `Near` pairs iff `ruleP m ε ε₀ n ≤ F n` for every `n`. -/
theorem powerBoundsAll_iff {m : MetricPar} (hζ : 0 < m.ζ) (hξ : 0 < m.ξ)
    (hη : 0 < m.η) (hβ : 0 < m.β) (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr)
    {ε ε₀ : ℝ} (hε : 0 ≤ ε) (h0 : 0 ≤ ε₀) {F : ℕ → ℝ} :
    PowerBoundsAll m ε ε₀ F ↔ ∀ n, ruleP m ε ε₀ n ≤ F n := by
  constructor
  · intro hF n
    obtain ⟨N, N', hpar, hNear, hOk, hOk', hS, hS', hEdge, p, p', hc, hc', hGrow⟩ :=
      both_grow hζ hξ hη hβ hp₀ hω hε h0
    refine le_of_forall_lt fun B hB => ?_
    obtain ⟨s, hrank, herr⟩ := (hGrow n).2 B hB
    have hb := hF Unit Unit Bool Unit TreeSt N N' hpar hNear hOk hOk' hS hS' hEdge
      p p' hc hc' s
    rw [hrank] at hb
    exact herr.trans_le hb
  · intro hF H A Ar ι St _ _ N N' hpar hNear hOk hOk' hS hS' hEdge p p' hc hc' s
    subst m
    have hb := (near_both hNear hEdge hOk hOk' hS hS' hξ hη hβ.le hε h0 hc hc' s).2.1
    exact hb.trans (hF _)

/-- The exact gap between the uncoupled `powerSharp` and the coupled `ruleP`:
`2β` times the sum of the gaps `sharp − ruleL` at all earlier horizons. -/
theorem powerSharp_sub_ruleP (m : MetricPar) (ε ε₀ : ℝ) (n : ℕ) :
    powerSharp m ε ε₀ n - ruleP m ε ε₀ n =
      2 * m.β * ∑ k ∈ range n, (sharp m ε ε₀ k - ruleL m ε ε₀ k) := by
  induction n with
  | zero => simp [powerSharp_zero, ruleP, ruleBounds]
  | succ n ih =>
      rw [powerSharp_succ, ruleP_succ]
      calc
        powerSharp m ε ε₀ n + (ε + 2 * (m.β * (sharp m ε ε₀ n + ε / m.η))) -
            (ruleP m ε ε₀ n + ε + shiftOf m ε (ruleL m ε ε₀ n)) =
          (powerSharp m ε ε₀ n - ruleP m ε ε₀ n) +
            (2 * (m.β * (sharp m ε ε₀ n + ε / m.η)) -
              shiftOf m ε (ruleL m ε ε₀ n)) := by ring
        _ = 2 * m.β * ∑ k ∈ range n, (sharp m ε ε₀ k - ruleL m ε ε₀ k) +
            (2 * (m.β * (sharp m ε ε₀ n + ε / m.η)) -
              shiftOf m ε (ruleL m ε ε₀ n)) := by rw [ih]
        _ = 2 * m.β * ∑ k ∈ range (n + 1), (sharp m ε ε₀ k - ruleL m ε ε₀ k) := by
          rw [sum_range_succ]
          unfold shiftOf
          ring

/-- At horizon zero the two bounds agree. -/
theorem ruleP_eq_powerSharp_zero (m : MetricPar) (ε ε₀ : ℝ) :
    ruleP m ε ε₀ 0 = powerSharp m ε ε₀ 0 := by
  simp [powerSharp_zero, ruleP, ruleBounds]

/-- At horizon one the two bounds agree. -/
theorem ruleP_eq_powerSharp_one (m : MetricPar) (ε ε₀ : ℝ) :
    ruleP m ε ε₀ 1 = powerSharp m ε ε₀ 1 := by
  rw [ruleP_succ, powerSharp_succ, ruleP_eq_powerSharp_zero]
  simp [ruleP, ruleL, ruleBounds, sharp, shiftOf]
  ring

/-- With no reaction (`β = 0`) the two bounds agree at every horizon. -/
theorem ruleP_eq_powerSharp_of_beta_zero (m : MetricPar) (hβ : m.β = 0)
    (ε ε₀ : ℝ) : ∀ n, ruleP m ε ε₀ n = powerSharp m ε ε₀ n
  | 0 => ruleP_eq_powerSharp_zero m ε ε₀
  | n + 1 => by
      rw [ruleP_succ, powerSharp_succ, ruleP_eq_powerSharp_of_beta_zero m hβ ε ε₀ n]
      simp [shiftOf, hβ]

/-- Under the positive metric parameters of `both_grow`, `powerSharp` is not the least power
bound for `ε > 0` from horizon two on: the valid bound `ruleP` is strictly smaller. -/
theorem powerSharp_not_least :
    ∃ m : MetricPar, 0 < m.ζ ∧ 0 < m.ξ ∧ 0 < m.η ∧ 0 < m.β ∧ 0 < m.p₀ ∧ 0 < m.ωr ∧
      ∃ ε ε₀ : ℝ, 0 < ε ∧ 0 ≤ ε₀ ∧ ruleP m ε ε₀ 2 < powerSharp m ε ε₀ 2 := by
  refine ⟨⟨1, 1, 1, 1, 1, 1, 1⟩, ?_⟩
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, 1, 0,
    by norm_num, by norm_num, ?_⟩
  exact ruleP_lt_powerSharp (m := ⟨1, 1, 1, 1, 1, 1, 1⟩) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end PowerSharpCompare
end Rough
end SafeAgents

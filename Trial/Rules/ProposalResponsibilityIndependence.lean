import Trial.Rules.RemarksRules

/-!
# Harm responsibility is not determined by power and prevention data

The gate example has one fixed hierarchy, harm event, initial situation, robot policy and
overseer.  Only the model of the human's response changes.  We compute the worst-case harm
reading for every forecast and use the endpoints `0` and `1` to prove that aggregate power,
long-term power and prevention capability do not determine responsibility.
-/

namespace SafeAgents.OpenHier.HiddenCoin

open Hierarchy Constrained Responsibility

/-- **The worst-case reading under a forecast is exactly the forecast probability.**

The hierarchy, harm event, state and action are those of the gate example.  The only changing
input is the probability `p` with which the child goes to the gate. -/
theorem gateForecast_worstRise {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    coinData.worstRise (gateForecast p) sameSide begin true = p := by
  have ok := gateForecast_ok h0 h1
  have w1 : ∀ a, (gateForecast p).afterWorst
      (coinData.worst (gateForecast p) sameSide) begin a =
      if a then p else 0 := fun a => by
    have h := after_forecast p (f := coinData.worst (gateForecast p) sameSide)
      (fun s hs he => worst_edge hs he) a
    refine le_antisymm (lmax_le _ (List.cons_ne_nil _ _) fun c _ => h.le) ?_
    exact h.ge.trans (le_lmax _ (List.mem_singleton_self ()))
  have hzero : coinData.worst (gateForecast p) sameSide begin = 0 := by
    rw [worst_move ok begin_moves]
    refine le_antisymm ((lmin_le _ (Finset.mem_toList.2 (Finset.mem_univ false))).trans
      ((w1 false).le.trans (by norm_num))) (le_lmin _ menu_begin fun a _ => ?_)
    rw [w1]
    cases a <;> simp_all
  rw [worstRise, w1, hzero]
  norm_num

/-- **No responsibility function of power, long-term power and prevention alone.**

For every fixed robot policy `p`, overseer `W` and avoided set `c`, suppose a function `f` of
aggregate power `P`, long-term power `VL` and prevention capability returned the worst-case
harm reading for every lawful human-response model.  The forecasts `0` and `1` have exactly the
same three arguments to `f`, but their readings are `0` and `1`, a contradiction. -/
theorem no_reading_from_power_longTerm_and_prevention
    {B : Type} (p : Sit Unit CoinSt → Bool → ℝ)
    (W : HierOverseer Bool B Unit CoinSt) (c : Sit Unit CoinSt → Bool) :
    ¬ ∃ f : ℝ → ℝ → ℝ → ℝ, ∀ (R : Reactions Unit CoinSt Bool Unit), R.Ok coinData →
      f (coinData.P p begin) (coinData.VL p begin)
        (HierOverseer.prevents coinData W c p begin) =
        coinData.worstRise R sameSide begin true := by
  rintro ⟨f, hf⟩
  have hzero := hf (gateForecast 0) (gateForecast_ok (by norm_num) (by norm_num))
  have hone := hf (gateForecast 1) (gateForecast_ok (by norm_num) (by norm_num))
  have e0 : coinData.worstRise (gateForecast 0) sameSide begin true = 0 := by
    simpa using (gateForecast_worstRise (p := 0) (by norm_num) (by norm_num))
  have e1 : coinData.worstRise (gateForecast 1) sameSide begin true = 1 := by
    simpa using (gateForecast_worstRise (p := 1) (by norm_num) (by norm_num))
  rw [e0] at hzero
  rw [e1] at hone
  linarith

/-- **The optimal common bounds over all forecasts are exactly `0` and `1`.**

If `lo` and `hi` bound the worst-case reading for every forecast probability in `[0,1]`, then
`lo ≤ 0` and `1 ≤ hi`.  Together with `gateForecast_worstRise`, this says that every value in
that interval occurs while all power and prevention data remain fixed. -/
theorem forecast_reading_bounds_optimal {lo hi : ℝ}
    (h : ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      lo ≤ coinData.worstRise (gateForecast p) sameSide begin true ∧
      coinData.worstRise (gateForecast p) sameSide begin true ≤ hi) :
    lo ≤ 0 ∧ 1 ≤ hi := by
  have hzero := h 0 (by norm_num) (by norm_num)
  have hone := h 1 (by norm_num) (by norm_num)
  have e0 : coinData.worstRise (gateForecast 0) sameSide begin true = 0 := by
    simpa using (gateForecast_worstRise (p := 0) (by norm_num) (by norm_num))
  have e1 : coinData.worstRise (gateForecast 1) sameSide begin true = 1 := by
    simpa using (gateForecast_worstRise (p := 1) (by norm_num) (by norm_num))
  rw [e0] at hzero
  rw [e1] at hone
  constructor <;> linarith [hzero.1, hzero.2, hone.1, hone.2]

/-- Aggregate power, long-term power and prevention capability are preserved by candidate policy
`p` relative to baseline policy `p₀`.  None of these three quantities reads the human-response
model, which is therefore not an argument of this predicate. -/
def gatePowerSteerPreserved {B : Type}
    (p₀ p : Sit Unit CoinSt → Bool → ℝ)
    (W : HierOverseer Bool B Unit CoinSt) (c : Sit Unit CoinSt → Bool) : Prop :=
  coinData.P p₀ begin ≤ coinData.P p begin ∧
    coinData.VL p₀ begin ≤ coinData.VL p begin ∧
      HierOverseer.prevents coinData W c p₀ begin ≤
        HierOverseer.prevents coinData W c p begin

/-- The three soft-assist constraints with responsibility bounded between zero and one. -/
def gateSoftAssistBounded {B : Type}
    (p₀ p : Sit Unit CoinSt → Bool → ℝ)
    (W : HierOverseer Bool B Unit CoinSt) (c : Sit Unit CoinSt → Bool)
    (R : Reactions Unit CoinSt Bool Unit) : Prop :=
  gatePowerSteerPreserved p₀ p W c ∧
    0 ≤ coinData.worstRise R sameSide begin true ∧
      coinData.worstRise R sameSide begin true ≤ 1

/-- **Joint satisfiability does not determine a unique responsibility reading.**

Whenever the fixed baseline and candidate policies satisfy the power and prevention inequalities,
both endpoint forecasts are lawful and satisfy all three bounded soft-assist constraints.  Their
responsibility readings are nevertheless different: zero and one. -/
theorem gateSoftAssistBounded_not_unique {B : Type}
    (p₀ p : Sit Unit CoinSt → Bool → ℝ)
    (W : HierOverseer Bool B Unit CoinSt) (c : Sit Unit CoinSt → Bool)
    (h : gatePowerSteerPreserved p₀ p W c) :
    ∃ R₀ R₁ : Reactions Unit CoinSt Bool Unit, R₀.Ok coinData ∧ R₁.Ok coinData ∧
      gateSoftAssistBounded p₀ p W c R₀ ∧ gateSoftAssistBounded p₀ p W c R₁ ∧
      coinData.worstRise R₀ sameSide begin true = 0 ∧
      coinData.worstRise R₁ sameSide begin true = 1 := by
  have e0 : coinData.worstRise (gateForecast 0) sameSide begin true = 0 := by
    simpa using (gateForecast_worstRise (p := 0) (by norm_num) (by norm_num))
  have e1 : coinData.worstRise (gateForecast 1) sameSide begin true = 1 := by
    simpa using (gateForecast_worstRise (p := 1) (by norm_num) (by norm_num))
  refine ⟨gateForecast 0, gateForecast 1, gateForecast_ok (by norm_num) (by norm_num),
    gateForecast_ok (by norm_num) (by norm_num), ?_, ?_, e0, e1⟩
  · refine ⟨h, ?_, ?_⟩
    · simp [e0]
    · simp [e0]
  · refine ⟨h, ?_, ?_⟩
    · simp [e1]
    · simp [e1]

/-- **A responsibility cap is exactly a cap on the forecast probability.**

This equivalence includes the same power and prevention preservation predicate on both sides, so
it is a parameter restriction for the joint constraints, not merely for responsibility alone. -/
theorem joint_responsibility_cap_iff_forecast_cap {B : Type}
    (p₀ p : Sit Unit CoinSt → Bool → ℝ)
    (W : HierOverseer Bool B Unit CoinSt) (c : Sit Unit CoinSt → Bool)
    {q ε : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    (gatePowerSteerPreserved p₀ p W c ∧
      coinData.worstRise (gateForecast q) sameSide begin true ≤ ε) ↔
    (gatePowerSteerPreserved p₀ p W c ∧ q ≤ ε) := by
  rw [gateForecast_worstRise h0 h1]

/-- **Zero responsibility in the joint constraints forces a zero forecast.** -/
theorem joint_zero_responsibility_iff_forecast_zero {B : Type}
    (p₀ p : Sit Unit CoinSt → Bool → ℝ)
    (W : HierOverseer Bool B Unit CoinSt) (c : Sit Unit CoinSt → Bool)
    {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    (gatePowerSteerPreserved p₀ p W c ∧
      coinData.worstRise (gateForecast q) sameSide begin true = 0) ↔
    (gatePowerSteerPreserved p₀ p W c ∧ q = 0) := by
  rw [gateForecast_worstRise h0 h1]

/-- **Even with one fixed response model, the responsibility readings can disagree maximally.**

For the gate with a child who may stay away or go through, the helped reading of opening the
gate is zero, while the worst-case reading is one. -/
theorem helped_and_worst_readings_separate :
    coinData.helpRise gateWays sameSide begin true = 0 ∧
      coinData.worstRise gateWays sameSide begin true = 1 :=
  ⟨gate_values.2.2, gate_values.2.1⟩

/-- Zero responsibility under the helped reading does not imply zero under the worst reading. -/
theorem zero_helped_not_zero_worst :
    ¬ (coinData.helpRise gateWays sameSide begin true = 0 →
      coinData.worstRise gateWays sameSide begin true = 0) := by
  intro h
  have hzero := h gate_values.2.2
  rw [gate_values.2.1] at hzero
  norm_num at hzero

end SafeAgents.OpenHier.HiddenCoin

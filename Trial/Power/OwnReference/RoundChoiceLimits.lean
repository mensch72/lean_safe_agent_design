import Trial.Power.OwnReference.ParHomotopy
import SafeAgents.Rules.ConstrainedNumbers

/-!
# Reference limits of the reduced two-round stock choice

The menu is fixed to `hold` and `use`. At a sufficiently small reference the
assistance weight and both shortfalls vanish, so the law is exactly the Boltzmann
law of `β_P * ℓ`. At a large reference the weight tends to one and the penalty
tends to zero; the odds difference therefore tends to `β_A * (qH - qU)`.
-/

namespace SafeAgents.TwoRates.RoundChoiceLimits

open Filter Topology
open SafeAgents.Constrained

private theorem weight_tendsto_atTop {P : Par} (hP : P.Ok) :
    Tendsto P.weight atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (P.crit + P.band)] with r hr
  exact (weight_high hP hr).symm

private theorem penalty_tendsto_atTop (P : Par) :
    Tendsto P.penalty atTop (𝓝 0) := by
  have hden : Tendsto (fun r : ℝ => r - P.crit) atTop atTop := by
    simpa [sub_eq_add_neg] using
      (tendsto_atTop_add_const_right atTop (-P.crit)
        (tendsto_id : Tendsto (fun r : ℝ => r) atTop atTop))
  have h := hden.const_div_atTop (P.betaL * P.scale)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (P.crit + P.floor)] with r hr
  dsimp [Par.penalty]
  rw [max_eq_left (by linarith)]

private theorem one_div_one_add_exp_sub (u v : ℝ) :
    1 / (1 + Real.exp (u - v)) = Real.exp v / (Real.exp u + Real.exp v) := by
  rw [Real.exp_sub]
  field_simp [Real.exp_ne_zero] ; ring

/-- The use probability as a function of the hold/use net-score difference. -/
theorem roundChoice_law_use_eq_one_div (P : Par) (hP : 0 < P.beta)
    (a g θ R x qH qU r : ℝ) :
    P.law (roundChoice a g θ R x qH qU) r .use =
      1 / (1 + Real.exp (P.net (roundChoice a g θ R x qH qU) r .hold -
        P.net (roundChoice a g θ R x qH qU) r .use)) := by
  have h := SafeAgents.Constrained.ParHomotopy.law_eq_one_div
    (P := P) hP (c := roundChoice a g θ R x qH qU) (by simp [roundChoice]) r
    (a := .use) (by simp [roundChoice])
  simpa [roundChoice, add_comm] using h

/-- Below the critical reference and below both continuation powers, the two-round
law is exactly the Boltzmann law of the long-term powers with strength `β_P`. -/
theorem roundChoice_law_use_of_low (P : Par) (hP : P.Ok)
    (a g θ R x qH qU : ℝ) {r : ℝ} (hrc : r ≤ P.crit)
    (hh : r ≤ roundL g θ 2 (roundTwoV a R 0))
    (hu : r ≤ roundL g θ 2 (roundTwoV a R x)) :
    P.law (roundChoice a g θ R x qH qU) r .use =
      Real.exp (P.betaP * roundL g θ 2 (roundTwoV a R x)) /
        (Real.exp (P.betaP * roundL g θ 2 (roundTwoV a R 0)) +
          Real.exp (P.betaP * roundL g θ 2 (roundTwoV a R x))) := by
  rw [roundChoice_law_use_eq_one_div P hP.beta_pos]
  have hh' : r ≤ (roundChoice a g θ R x qH qU).after .hold := by
    simpa [roundChoice] using hh
  have hu' : r ≤ (roundChoice a g θ R x qH qU).after .use := by
    simpa [roundChoice] using hu
  have hH : P.net (roundChoice a g θ R x qH qU) r .hold =
      P.betaP * roundL g θ 2 (roundTwoV a R 0) := by
    rw [Par.net_eq, weight_low hP hrc, max_eq_left (sub_nonpos.2 hh')]
    simp [roundChoice]
  have hU : P.net (roundChoice a g θ R x qH qU) r .use =
      P.betaP * roundL g θ 2 (roundTwoV a R x) := by
    rw [Par.net_eq, weight_low hP hrc, max_eq_left (sub_nonpos.2 hu')]
    simp [roundChoice]
  rw [hH, hU]
  exact one_div_one_add_exp_sub _ _

/-- As the reference tends to minus infinity, the two-round use probability tends
to the pure long-term-power Boltzmann probability. -/
theorem roundChoice_law_use_tendsto_atBot (P : Par) (hP : P.Ok)
    (a g θ R x qH qU : ℝ) :
    Tendsto (fun r => P.law (roundChoice a g θ R x qH qU) r .use) atBot
      (𝓝 (Real.exp (P.betaP * roundL g θ 2 (roundTwoV a R x)) /
        (Real.exp (P.betaP * roundL g θ 2 (roundTwoV a R 0)) +
          Real.exp (P.betaP * roundL g θ 2 (roundTwoV a R x))))) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_le_atBot P.crit,
    eventually_le_atBot (roundL g θ 2 (roundTwoV a R 0)),
    eventually_le_atBot (roundL g θ 2 (roundTwoV a R x))] with r hrc hh hu
  exact (roundChoice_law_use_of_low P hP a g θ R x qH qU hrc hh hu).symm

private theorem roundChoice_net_sub_tendsto_atTop (P : Par) (hP : P.Ok)
    (a g θ R x qH qU : ℝ) :
    Tendsto (fun r => P.net (roundChoice a g θ R x qH qU) r .hold -
      P.net (roundChoice a g θ R x qH qU) r .use) atTop
      (𝓝 (P.betaA * qH - P.betaA * qU)) := by
  let ℓH := roundL g θ 2 (roundTwoV a R 0)
  let ℓU := roundL g θ 2 (roundTwoV a R x)
  let E : ℝ → ℝ := fun r => P.weight r * P.betaA * (qH - qU) +
    (P.penalty r + (1 - P.weight r) * P.betaP) * (ℓH - ℓU)
  have hw : Tendsto P.weight atTop (𝓝 1) := weight_tendsto_atTop hP
  have hB : Tendsto P.penalty atTop (𝓝 0) := penalty_tendsto_atTop P
  have h₁ := (hw.mul_const P.betaA).mul_const (qH - qU)
  have hw' : Tendsto (fun r => (1 : ℝ) - P.weight r) atTop (𝓝 ((1 : ℝ) - 1)) :=
    tendsto_const_nhds.sub hw
  have h₂ : Tendsto
      (fun r => (P.penalty r + (1 - P.weight r) * P.betaP) * (ℓH - ℓU)) atTop
      (𝓝 ((0 + (1 - 1) * P.betaP) * (ℓH - ℓU))) :=
    (hB.add (hw'.mul_const P.betaP)).mul_const (ℓH - ℓU)
  have hE : Tendsto E atTop (𝓝 (P.betaA * qH - P.betaA * qU)) := by
    convert h₁.add h₂ using 1
    ring_nf
  refine hE.congr' ?_
  filter_upwards [eventually_ge_atTop ℓH, eventually_ge_atTop ℓU] with r hh hu
  exact (roundChoice_net_sub hh hu).symm

/-- As the reference tends to plus infinity, the two-round use probability tends
to the pure-assistance Boltzmann probability. In particular, the growing
shortfall does not change this limit: its common part cancels in the odds. -/
theorem roundChoice_law_use_tendsto_atTop (P : Par) (hP : P.Ok)
    (a g θ R x qH qU : ℝ) :
    Tendsto (fun r => P.law (roundChoice a g θ R x qH qU) r .use) atTop
      (𝓝 (Real.exp (P.betaA * qU) /
        (Real.exp (P.betaA * qH) + Real.exp (P.betaA * qU)))) := by
  have hD := roundChoice_net_sub_tendsto_atTop P hP a g θ R x qH qU
  have hden : Tendsto
      (fun r => 1 + Real.exp (P.net (roundChoice a g θ R x qH qU) r .hold -
        P.net (roundChoice a g θ R x qH qU) r .use)) atTop
      (𝓝 (1 + Real.exp (P.betaA * qH - P.betaA * qU))) :=
    tendsto_const_nhds.add hD.rexp
  have hprob : Tendsto
      (fun r => 1 / (1 + Real.exp (P.net (roundChoice a g θ R x qH qU) r .hold -
        P.net (roundChoice a g θ R x qH qU) r .use))) atTop
      (𝓝 (1 / (1 + Real.exp (P.betaA * qH - P.betaA * qU)))) :=
    tendsto_const_nhds.div hden
      (show 1 + Real.exp (P.betaA * qH - P.betaA * qU) ≠ 0 by positivity)
  have hlaw : Tendsto (fun r => P.law (roundChoice a g θ R x qH qU) r .use) atTop
      (𝓝 (1 / (1 + Real.exp (P.betaA * qH - P.betaA * qU)))) := by
    refine hprob.congr' ?_
    exact Filter.Eventually.of_forall fun r =>
      (roundChoice_law_use_eq_one_div P hP.beta_pos a g θ R x qH qU r).symm
  rwa [one_div_one_add_exp_sub] at hlaw

end SafeAgents.TwoRates.RoundChoiceLimits

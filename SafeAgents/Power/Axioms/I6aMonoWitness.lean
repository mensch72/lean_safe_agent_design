import SafeAgents.Power.Axioms.I6VerdictsClaim
import SafeAgents.Power.Axioms.LevelCEndSat
import SafeAgents.Power.Axioms.SMFirstIPPowClaim
import SafeAgents.Power.Axioms.SMSuffI

/-!
# The hypotheses of the monotone (I6a) findings can be met

`FindingI6aPowerWCMono`, `FindingI6aPowerWCCDtEndMono` and `FindingI6aPowerWCCDtrEndMono`
conclude `f x = α x ^ ζ` from the level C, the sum form `I = F (Σ f(C))` with an increasing
inner function `f`, and (I6a). In the library only the zero power `SMLeak.zeroI` was known to
meet (I6a) on the Tick domain, and an increasing `f` excludes it; so the findings could have
held emptily. They do not.

* The object `powSumIP C α n`: the individual power `Σ_g α (C_h^g)^n` (the plain sum of the
  capabilities for `α = 1`, `n = 1`). It is a witness, not a proposed metric.
* It has the sum form with `f x = α x ^ n` and `F = id` (`tickIPSumForm_powSumIP`), and it meets
  (I6a) for every capability object: scaling the capabilities by `γ` scales the power by `γ ^ n`
  (`axiomI6aTick_powSumIP`).
* With `levelCEndGAC 1` all hypotheses of the three findings hold together, for every `α > 0`
  and `n ≠ 0` (`exists_tick_hypotheses`). So the findings are not empty, and their conclusion
  cannot be sharpened: every positive factor and every positive whole exponent occur.
* The same holds on the SemiMarkov domain, for `FindingI6aPowerSMMono`,
  `FindingI6aPowerSMCDtEndMono` and `FindingI6aPowerSMCFtEndMono` (`smIPSumForm_powSumIP`,
  `axiomI6aSM_powSumIP`, `exists_sm_hypotheses`).

Q1 for lotteries and Q3, the named hypotheses of two of the findings, do not concern `C`, `I`,
`f` and `F`; the proofs of the findings with an increasing `f` do not use them.
-/

namespace SafeAgents

namespace I6aMono

open Set
open Classical

/-- **the power sum of the capabilities** as an individual power: `Σ_g α (C_h^g(x))^n` over the
goals of the human. A witness for the (I6a) findings with an increasing inner function, not a
proposed metric.

* `C`: the capability object (level C) over ℝ
* `α`: the factor
* `n`: the exponent

The result is an individual power object over ℝ, with the rule family of `C`. -/
noncomputable def powSumIP (C : GACObject ℝ) (α : ℝ) (n : ℕ) : IPObject ℝ where
  rule := C.rule
  val := fun {_ _ _ _} W H π h x =>
    ∑ᶠ g ∈ {g | (H.goals h).carrier g}, α * C.val W H π h g x ^ n

/-- **the value of the object for listed goals** on the Tick domain: the sum over the set of the
listed goals.

* `σ`: the situation of the Tick domain over ℝ
* `C`: the capability object over ℝ
* `α`, `n`: the factor and the exponent
* `h`: the human (implicit)
* `goals`, `tg`, `vol`: the listed goals of `h`, their targets and volumes (implicit)
* `hL`: the goal set of `h` is this list
* `x`: the state

The result is `σ.ipv (powSumIP C α n) h x = Σ_{g ∈ goals.toFinset} α (C_h^g(x))^n`. -/
theorem ipv_powSumIP (σ : TickSit ℝ) (C : GACObject ℝ) (α : ℝ) (n : ℕ) {h : σ.S.M}
    {goals : List σ.Γ} {tg : σ.Γ → σ.X → Bool} {vol : σ.Γ → ℝ}
    (hL : σ.H.goals h = GoalSet.listed goals tg vol) (x : σ.X) :
    σ.ipv (powSumIP C α n) h x = ∑ g ∈ goals.toFinset, α * σ.capv C h g x ^ n := by
  show (∑ᶠ g ∈ {g | (σ.H.goals h).carrier g}, α * C.val σ.W σ.H σ.π h g x ^ n) = _
  rw [hL]
  exact finsum_mem_listed goals _

/-- **the inner function `x ↦ α x ^ n` is strictly increasing on `[0, 1]`** for a positive factor
and a positive exponent.

* `α`: the factor (implicit)
* `hα`: `0 < α`
* `n`: the exponent (implicit)
* `hn`: `n ≠ 0`

The result is `StrictMonoOn (fun x => α * x ^ n) (Icc 0 1)`. -/
theorem strictMonoOn_mul_pow {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : n ≠ 0) :
    StrictMonoOn (fun x : ℝ => α * x ^ n) (Icc 0 1) :=
  fun _ hx _ _ hxy => mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hxy hx.1 hn) hα

/-- **the sum form of the object** on the Tick domain: `I = F (Σ f(C))` on realised profiles with
`f x = α x ^ n` and `F = id`.

* `C`: the capability object over ℝ
* `α`: the factor
* `n`: the exponent (implicit)
* `hn`: `n ≠ 0`, which gives `f 0 = 0`

The result is `TickIPSumForm C (powSumIP C α n) (fun x => α * x ^ n) id`. -/
theorem tickIPSumForm_powSumIP (C : GACObject ℝ) (α : ℝ) {n : ℕ} (hn : n ≠ 0) :
    TickIPSumForm C (powSumIP C α n) (fun x => α * x ^ n) id := by
  refine ⟨(continuous_const.mul (continuous_pow n)).continuousOn, by simp [hn], continuousOn_id,
    strictMonoOn_id, ?_⟩
  rintro m v ⟨σ, h, x, goals, tg, vol, -, -, hL, hnd, -, rfl, rfl⟩
  rw [ipv_powSumIP σ C α n hL, List.sum_toFinset _ hnd, Multiset.map_coe, List.map_map,
    Multiset.sum_coe]
  rfl

/-- **scaled capabilities scale the object**: if the capabilities of all goals of a counted human
at `x₁` are `γ` times those at `x₂`, the power at `x₁` is `γ ^ n` times the power at `x₂`.

* `σ`: the situation of the Tick domain over ℝ (implicit)
* `C`: the capability object over ℝ
* `α`, `n`: the factor and the exponent
* `h`: the human (implicit)
* `hA`: `σ` is admissible
* `hh`: `h` is a counted human
* `x₁`, `x₂`: the two states (implicit)
* `γ`: the scaling factor (implicit)
* `hs`: the capability of every goal of `h` at `x₁` is `γ` times that at `x₂`

The result is `σ.ipv (powSumIP C α n) h x₁ = γ ^ n * σ.ipv (powSumIP C α n) h x₂`. -/
theorem ipv_powSumIP_scale {σ : TickSit ℝ} (C : GACObject ℝ) (α : ℝ) (n : ℕ) {h : σ.S.M}
    (hA : σ.Adm) (hh : h ∈ σ.humans) {x₁ x₂ : σ.X} {γ : ℝ}
    (hs : ∀ g, (σ.H.goals h).carrier g → σ.capv C h g x₁ = γ * σ.capv C h g x₂) :
    σ.ipv (powSumIP C α n) h x₁ = γ ^ n * σ.ipv (powSumIP C α n) h x₂ := by
  obtain ⟨goals, tg, vol, hL⟩ := hA.1.listed h hh
  rw [ipv_powSumIP σ C α n hL, ipv_powSumIP σ C α n hL, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g hg => ?_
  rw [hs g (by rw [hL]; exact List.mem_toFinset.1 hg), mul_pow]
  ring

/-- **the object meets (I6a) on the Tick domain**, for every capability object: under the premise
of (I6a) both powers are scaled by `γ ^ n > 0`, so their strict order is kept.

* `C`: the capability object over ℝ
* `α`, `n`: the factor and the exponent

The result is `AxiomI6aTick C (powSumIP C α n)`. -/
theorem axiomI6aTick_powSumIP (C : GACObject ℝ) (α : ℝ) (n : ℕ) :
    AxiomI6aTick C (powSumIP C α n) := by
  intro σ h x₁ x₂ σ' h' x₁' x₂' γ hA hA' hh hh' hγ0 _ hs hs' hlt
  rw [ipv_powSumIP_scale C α n hA hh hs, ipv_powSumIP_scale C α n hA' hh' hs']
  exact mul_lt_mul_of_pos_left hlt (pow_pos hγ0 n)

/-- **every singleton profile `{y}` with `0 < y ≤ 1` is realised** on the Tick domain by
`levelCEndGAC 1`, with any individual power object: `{1}` is realised
(`SMLeak.tick_realise_one`) and scaled profiles are (`TickScaled.scaledRealised_levelCEndGAC`).

* `y`: a number
* `I`: the individual power object

The result is `∀ y, 0 < y → y ≤ 1 → ∃ v, TickIPAt (levelCEndGAC 1) I {y} v`. -/
theorem tick_singletons (I : IPObject ℝ) :
    ∀ y : ℝ, 0 < y → y ≤ 1 → ∃ v, TickIPAt (levelCEndGAC 1) I {y} v := by
  intro y hy0 hy1
  obtain ⟨v, hv⟩ := SMLeak.tick_realise_one I
  rcases hy1.lt_or_eq with hy1 | rfl
  · obtain ⟨w, hw⟩ := TickScaled.scaledRealised_levelCEndGAC I {1} v y hv hy0 hy1
    exact ⟨w, by simpa using hw⟩
  · exact ⟨v, hv⟩

/-- **the hypotheses of the (I6a) findings with an increasing inner function are met** on the
Tick domain [proved]: for every factor `α > 0` and exponent `n ≠ 0`, `levelCEndGAC 1` with the
power `powSumIP (levelCEndGAC 1) α n`, the inner function `f x = α x ^ n` and `F = id` meets the
level C with (C4-t) and (C5a) read at the end of the event, (CD-t), (CD-tr), the form
`TickGACPowForm`, the sum form, the monotonicity of `f`, (I6a), `ScaledRealised` and the
realisation of the singletons. These
are the hypotheses on `C`, `I`, `f`, `F` of `FindingI6aPowerWCMono`,
`FindingI6aPowerWCCDtEndMono` and `FindingI6aPowerWCCDtrEndMono` together, so none of the three
holds emptily; and since every `α > 0` and every whole `ζ = n ≥ 1` occur, their conclusion
`f x = α x ^ ζ` cannot be sharpened to one factor or one exponent.

* `α`: the factor (implicit)
* `hα`: `0 < α`
* `n`: the exponent (implicit)
* `hn`: `n ≠ 0`

The result is the existence of `C`, `I` and `F` with these properties for `f x = α x ^ n`. -/
theorem exists_tick_hypotheses {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : n ≠ 0) :
    ∃ (C : GACObject ℝ) (I : IPObject ℝ) (F : ℝ → ℝ), AxiomC1cTick C ∧ AxiomC2aTick C ∧
      AxiomC3t C ∧ AxiomC4tEnd C ∧ AxiomC5aTickEnd C ∧ AxiomCDtTick C ∧ AxiomCDtrTick C ∧
      TickGACPowForm C ∧ TickIPSumForm C I (fun x => α * x ^ n) F ∧
      StrictMonoOn (fun x : ℝ => α * x ^ n) (Icc 0 1) ∧ AxiomI6aTick C I ∧
      ScaledRealised C I ∧ ∀ y : ℝ, 0 < y → y ≤ 1 → ∃ v, TickIPAt C I {y} v :=
  ⟨levelCEndGAC 1, powSumIP (levelCEndGAC 1) α n, id, levelCEndGAC_axiomC1cTick 1,
    levelCEndGAC_axiomC2aTick zero_le_one, levelCEndGAC_axiomC3t one_pos,
    levelCEndGAC_axiomC4tEnd zero_le_one, levelCEndGAC_axiomC5aTickEnd zero_le_one,
    levelCEndGAC_axiomCDtTick, levelCEndGAC_axiomCDtrTick, tickGACPowForm_levelCEndGAC,
    tickIPSumForm_powSumIP _ α hn, strictMonoOn_mul_pow hα hn, axiomI6aTick_powSumIP _ α n,
    TickScaled.scaledRealised_levelCEndGAC _, tick_singletons _⟩

/-! ### The SemiMarkov domain -/

/-- **the value of the object for listed goals** on the SemiMarkov domain: the sum over the set
of the listed goals.

* `σ`: the situation of the SemiMarkov domain over ℝ
* `C`: the capability object over ℝ
* `α`, `n`: the factor and the exponent
* `h`: the human (implicit)
* `goals`, `tg`, `vol`: the listed goals of `h`, their targets and volumes (implicit)
* `hL`: the goal set of `h` is this list
* `x`: the state

The result is `σ.ipv (powSumIP C α n) h x = Σ_{g ∈ goals.toFinset} α (C_h^g(x))^n`. -/
theorem sm_ipv_powSumIP (σ : SemiMarkovSit ℝ) (C : GACObject ℝ) (α : ℝ) (n : ℕ) {h : σ.S.M}
    {goals : List σ.Γ} {tg : σ.Γ → σ.X → Bool} {vol : σ.Γ → ℝ}
    (hL : σ.H.goals h = GoalSet.listed goals tg vol) (x : σ.X) :
    σ.ipv (powSumIP C α n) h x = ∑ g ∈ goals.toFinset, α * σ.capv C h g x ^ n := by
  show (∑ᶠ g ∈ {g | (σ.H.goals h).carrier g}, α * C.val σ.W σ.H σ.π h g x ^ n) = _
  rw [hL]
  exact finsum_mem_listed goals _

/-- **the sum form of the object** on the SemiMarkov domain: `I = F (Σ f(C))` on realised
profiles with `f x = α x ^ n` and `F = id`.

* `C`: the capability object over ℝ
* `α`: the factor
* `n`: the exponent (implicit)
* `hn`: `n ≠ 0`, which gives `f 0 = 0`

The result is `SMIPSumForm C (powSumIP C α n) (fun x => α * x ^ n) id`. -/
theorem smIPSumForm_powSumIP (C : GACObject ℝ) (α : ℝ) {n : ℕ} (hn : n ≠ 0) :
    SMIPSumForm C (powSumIP C α n) (fun x => α * x ^ n) id := by
  refine ⟨(continuous_const.mul (continuous_pow n)).continuousOn, by simp [hn], continuousOn_id,
    strictMonoOn_id, ?_⟩
  rintro m v ⟨σ, h, x, goals, tg, vol, -, -, hL, hnd, -, rfl, rfl⟩
  rw [sm_ipv_powSumIP σ C α n hL, List.sum_toFinset _ hnd, Multiset.map_coe, List.map_map,
    Multiset.sum_coe]
  rfl

/-- **scaled capabilities scale the object** on the SemiMarkov domain: if the capabilities of all
goals of a counted human at `x₁` are `γ` times those at `x₂`, the power at `x₁` is `γ ^ n` times
the power at `x₂`.

* `σ`: the situation of the SemiMarkov domain over ℝ (implicit)
* `C`: the capability object over ℝ
* `α`, `n`: the factor and the exponent
* `h`: the human (implicit)
* `hA`: `σ` is admissible
* `hh`: `h` is a counted human
* `x₁`, `x₂`: the two states (implicit)
* `γ`: the scaling factor (implicit)
* `hs`: the capability of every goal of `h` at `x₁` is `γ` times that at `x₂`

The result is `σ.ipv (powSumIP C α n) h x₁ = γ ^ n * σ.ipv (powSumIP C α n) h x₂`. -/
theorem sm_ipv_powSumIP_scale {σ : SemiMarkovSit ℝ} (C : GACObject ℝ) (α : ℝ) (n : ℕ)
    {h : σ.S.M} (hA : σ.Adm) (hh : h ∈ σ.humans) {x₁ x₂ : σ.X} {γ : ℝ}
    (hs : ∀ g, (σ.H.goals h).carrier g → σ.capv C h g x₁ = γ * σ.capv C h g x₂) :
    σ.ipv (powSumIP C α n) h x₁ = γ ^ n * σ.ipv (powSumIP C α n) h x₂ := by
  obtain ⟨goals, tg, vol, hL⟩ := hA.1.listed h hh
  rw [sm_ipv_powSumIP σ C α n hL, sm_ipv_powSumIP σ C α n hL, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g hg => ?_
  rw [hs g (by rw [hL]; exact List.mem_toFinset.1 hg), mul_pow]
  ring

/-- **the object meets (I6a) on the SemiMarkov domain**, for every capability object: under the
premise of (I6a) both powers are scaled by `γ ^ n > 0`, so their strict order is kept.

* `C`: the capability object over ℝ
* `α`, `n`: the factor and the exponent

The result is `AxiomI6aSM C (powSumIP C α n)`. -/
theorem axiomI6aSM_powSumIP (C : GACObject ℝ) (α : ℝ) (n : ℕ) :
    AxiomI6aSM C (powSumIP C α n) := by
  intro σ h x₁ x₂ σ' h' x₁' x₂' γ hA hA' hh hh' hγ0 _ hs hs' hlt
  rw [sm_ipv_powSumIP_scale C α n hA hh hs, sm_ipv_powSumIP_scale C α n hA' hh' hs']
  exact mul_lt_mul_of_pos_left hlt (pow_pos hγ0 n)

/-- **the hypotheses of the (I6a) findings with an increasing inner function are met** on the
SemiMarkov domain [proved]: for every factor `α > 0` and exponent `n ≠ 0`, `levelCEndGAC 1` with
the power `powSumIP (levelCEndGAC 1) α n`, the inner function `f x = α x ^ n` and `F = id` meets
the level C with (C4-t) and (C5a) read at the end of the event, (CD-t), (CF-t), the form
`SMGACPowForm`, the sum form, the monotonicity of `f`, (I6a), `ScaledRealisedSM` and the
realisation of the singletons. These
are the hypotheses on `C`, `I`, `f`, `F` of `FindingI6aPowerSMMono`,
`FindingI6aPowerSMCDtEndMono` and `FindingI6aPowerSMCFtEndMono` together, so none of the three
holds emptily; and their conclusion `f x = α x ^ ζ` cannot be sharpened to one factor or one
exponent.

* `α`: the factor (implicit)
* `hα`: `0 < α`
* `n`: the exponent (implicit)
* `hn`: `n ≠ 0`

The result is the existence of `C`, `I` and `F` with these properties for `f x = α x ^ n`. -/
theorem exists_sm_hypotheses {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : n ≠ 0) :
    ∃ (C : GACObject ℝ) (I : IPObject ℝ) (F : ℝ → ℝ), AxiomC1cSM C ∧ AxiomC2aSM C ∧
      AxiomC3tSM C ∧ AxiomC4tSMEnd C ∧ AxiomC5aSMEnd C ∧ AxiomCDtSM C ∧ AxiomCFtSM C ∧
      SMGACPowForm C ∧ SMIPSumForm C I (fun x => α * x ^ n) F ∧
      StrictMonoOn (fun x : ℝ => α * x ^ n) (Icc 0 1) ∧ AxiomI6aSM C I ∧
      ScaledRealisedSM C I ∧ ∀ y : ℝ, 0 < y → y ≤ 1 → ∃ v, SMIPAt C I {y} v :=
  ⟨levelCEndGAC 1, powSumIP (levelCEndGAC 1) α n, id, levelCEndGAC_axiomC1cSM 1,
    levelCEndGAC_axiomC2aSM zero_le_one, levelCEndGAC_axiomC3tSM one_pos,
    levelCEndGAC_axiomC4tSMEnd zero_le_one, levelCEndGAC_axiomC5aSMEnd zero_le_one,
    levelCEndGAC_axiomCDtSM, levelCEndGAC_axiomCFtSM, smGACPowForm_levelCEndGAC,
    smIPSumForm_powSumIP _ α hn, strictMonoOn_mul_pow hα hn, axiomI6aSM_powSumIP _ α n,
    SMScaled.scaledRealisedSM_levelCEndGAC _, fun _ hy0 hy1 => SMLeak.realise_single _ hy0 hy1⟩

end I6aMono

end SafeAgents

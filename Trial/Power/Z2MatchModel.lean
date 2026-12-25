import SafeAgents.Axiomatics.ClassicalProofs
import SafeAgents.Power.Axioms.SMZ2
import SafeAgents.Power.Axioms.SMZ2Forms
import Trial.Power.Z2Match

/-!
# The hypotheses of the claims with (I7-Zm) and (P8-Zm) hold together

The claims `TickZ2MatchNonneg`, `TickP8ZMatch`, `SMZ2MatchNonneg` and `SMP8ZMatch`
(`Trial/Power/Z2Match.lean`) are not empty (wave 12, task S3TI): for all `λ > 0` and `ζ > 1` the
capability in time `levelCEndGAC 1` and the power `I = λ ld ∑ C^ζ` (`Z2Gadget.powIP`) meet the
hypotheses of those on formula (2) (`z2MatchNonneg_hypotheses`), and with the aggregate `∑ I`, which
is not zero, those of the claims at the level P (`p8ZMatch_hypotheses`).  This is proved on the
SemiMarkov domain and passes to the Tick domain, whose situations are timed situations
(`axiomI7ZMatch_of_SM`, …).  So (I7-Zm) is strictly weaker than (I7-Z)
(`exists_axiomI7ZMatch_not_axiomI7Z`).
-/

namespace SafeAgents

open Set Z2Gadget

/-! ### From the SemiMarkov domain to the Tick domain -/

/-- **A pair of the proviso on the Tick domain is one of the timed situations**, with the duration
1 of the event of the first component.

* `σ₁`, `σ₂`: the two situations of the Tick domain (implicit)
* `x₁`, `r`: the pair of start states (implicit)
* `hD`: it meets the proviso on the Tick domain

The result is `DecidedPairSM` for the timed situations. -/
theorem decidedPairSM_of_tick {σ₁ σ₂ : TickSit ℝ} {x₁ : σ₁.X} {r : σ₂.X}
    (hD : DecidedPair σ₁ σ₂ x₁ r) :
    DecidedPairSM (levelCTimedOf σ₁) (levelCTimedOf σ₂) x₁ r 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hD
  refine ⟨one_pos, h1, h2, congrArg (Int.cast : ℤ → ℝ) h3, fun p hp => ?_, fun p hp => ?_, h6, h7⟩
  · simpa [levelCTimedOf] using congrArg (Int.cast : ℤ → ℝ) (h4 p hp)
  · simpa [levelCTimedOf] using congrArg (Int.cast : ℤ → ℝ) (h5 p hp)

/-- **(I7-Zm) on the SemiMarkov domain gives (I7-Zm) on the Tick domain.**

* `I`: the individual power (implicit)
* `h7`: (I7-Zm) on the timed part of the SemiMarkov domain

The result is (I7-Zm) on the Tick domain. -/
theorem axiomI7ZMatch_of_SM {I : IPObject ℝ} (h7 : AxiomI7ZSMMatch I) : AxiomI7ZMatch I :=
  fun σ₁ σ₂ μ κ h x₁ r hA₁ hA₂ hP hh hD hM =>
    h7 (levelCTimedOf σ₁) (levelCTimedOf σ₂) μ κ h x₁ r 1 (levelCTimedOf_adm hA₁)
      (levelCTimedOf_adm hA₂) (levelCTimedOf_parAdm hP) hh (decidedPairSM_of_tick hD) hM

/-- **(P8-Zm) on the SemiMarkov domain gives (P8-Zm) on the Tick domain**, where all weights are 1.

* `P`: the aggregate (implicit)
* `h8`: (P8-Zm) on the timed part of the SemiMarkov domain

The result is (P8-Zm) on the Tick domain. -/
theorem axiomP8ZMatch_of_SM {P : PPObject ℝ} (h8 : AxiomP8ZSMMatch P) : AxiomP8ZMatch P :=
  fun σ₁ σ₂ μ κ h x₁ r hA₁ hA₂ hP hh hD hM =>
    h8 (levelCTimedOf σ₁) (levelCTimedOf σ₂) μ κ h x₁ r 1 (levelCTimedOf_adm hA₁)
      (levelCTimedOf_adm hA₂) (levelCTimedOf_parAdm hP) hA₁.1.unitWeights hA₂.1.unitWeights hh
      (decidedPairSM_of_tick hD) hM

/-- **The sum form on the SemiMarkov domain gives that on the Tick domain.**

* `C`, `I`: the capability and the individual power (implicit)
* `f`, `F`: the inner and the outer function (implicit)
* `h`: the sum form on the SemiMarkov domain

The result is the sum form on the Tick domain with the same functions. -/
theorem tickIPSumForm_of_SM {C : GACObject ℝ} {I : IPObject ℝ} {f F : ℝ → ℝ}
    (h : SMIPSumForm C I f F) : TickIPSumForm C I f F :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun m v hm => h.2.2.2.2 m v (smIPAt_of_tick hm)⟩

/-- **The sum form at the pairs of (I7-Z) on the SemiMarkov domain gives that on the Tick
domain.**

* `C`, `I`: the capability and the individual power (implicit)
* `f`, `F`: the inner and the outer function (implicit)
* `h`: the sum form at the pairs of the SemiMarkov domain

The result is the sum form at the pairs of the Tick domain with the same functions. -/
theorem tickIPSumFormPar_of_SM {C : GACObject ℝ} {I : IPObject ℝ} {f F : ℝ → ℝ}
    (h : SMIPSumFormPar C I f F) : TickIPSumFormPar C I f F :=
  fun σ₁ σ₂ μ κ j x₁ r gl hA₁ hA₂ hP hj hD hnd hgl =>
    h (levelCTimedOf σ₁) (levelCTimedOf σ₂) μ κ j x₁ r 1 gl (levelCTimedOf_adm hA₁)
      (levelCTimedOf_adm hA₂) (levelCTimedOf_parAdm hP) hj (decidedPairSM_of_tick hD) hnd hgl

/-! ### The variants for the powers `λ ld ∑ C^ζ` -/

/-- **The powers `λ ld ∑ C^ζ` meet (I7-Zm)** on the SemiMarkov domain, for every factor and
exponent (`Z2Gadget.powIP_add`).

* `ω`: the rate of discount of the capability (implicit)
* `hω`: it is not negative
* `lam`, `ζ`: the factor and the exponent

The result is (I7-Zm) for the object. -/
theorem axiomI7ZSMMatch_powIP {ω : ℝ} (hω : 0 ≤ ω) (lam ζ : ℝ) :
    AxiomI7ZSMMatch (powIP (levelCEndGAC ω) lam ζ) :=
  fun _ _ _ _ _ _ _ _ hA₁ hA₂ hP hh hD hM =>
    powIP_add hω lam ζ hA₁ hA₂ hP hM.matching hM.owners hM.humans hM.ends₁ hM.ends₂ hh hD hM.kept

/-- **The sum of the individual powers meets (P8-Zm)** if the individual power meets (I7-Zm): with
one counted human the sum is the power of that human.

* `I`: the individual power (implicit)
* `h7`: (I7-Zm) on the timed part of the SemiMarkov domain

The result is (P8-Zm) for the aggregate `Z2Gadget.sumOfIP I`. -/
theorem axiomP8ZSMMatch_sumOfIP {I : IPObject ℝ} (h7 : AxiomI7ZSMMatch I) :
    AxiomP8ZSMMatch (sumOfIP I) := by
  intro σ₁ σ₂ μ κ h x₁ r d hA₁ hA₂ hP _ _ hh hD hM
  have hh₂ : σ₂.humans = [μ h] := by rw [hM.humans, hh]; rfl
  refine (ppv_sumOfIP I hP.1 (σ := (σ₁.par σ₂ μ κ).toSemiMarkovSit) hh _).trans ?_
  refine (h7 σ₁ σ₂ μ κ h x₁ r d hA₁ hA₂ hP (hh ▸ List.mem_singleton_self h) hD hM).trans ?_
  exact congrArg₂ (· + ·) (ppv_sumOfIP I hA₁.1 hh x₁).symm (ppv_sumOfIP I hA₂.1 hh₂ r).symm

/-- **The powers `λ ld ∑ C^ζ` have the sum form at the pairs of (I7-Z)**, for every capability:
the object is defined by it.

* `C`: the capability object
* `lam`, `ζ`: the factor and the exponent

The result is the sum form at the pairs with `f x = x ^ ζ` and `F S = λ ld S`. -/
theorem smIPSumFormPar_powIP (C : GACObject ℝ) (lam ζ : ℝ) :
    SMIPSumFormPar C (powIP C lam ζ) (fun x => x ^ ζ) (fun S => lam * Real.logb 2 S) :=
  fun σ₁ σ₂ μ κ _ x₁ r _ _ _ _ _ _ _ hnd hgl =>
    ipv_powIP_of_list (σ₁.par σ₂ μ κ).toSemiMarkovSit C lam ζ hnd hgl (x₁, r, .fresh)

/-! ### The claims on formula (2) are not empty -/

/-- **The hypotheses of `SMZ2MatchNonneg` and those of `TickZ2MatchNonneg` hold together** [proved]:
for all `λ > 0` and `ζ > 1` by the capability `levelCEndGAC 1`, the power `λ ld ∑ C^ζ`, `f x = x^ζ`
and `F S = λ ld S`.

* `lam`, `ζ`: the factor and the exponent (implicit)
* `hlam`, `hζ`: `0 < lam` and `1 < ζ`

The result is the two conjunctions of the hypotheses, each in the order of its claim. -/
theorem z2MatchNonneg_hypotheses {lam ζ : ℝ} (hlam : 0 < lam) (hζ : 1 < ζ) :
    let C := levelCEndGAC 1
    let I := powIP C lam ζ
    let f : ℝ → ℝ := fun x => x ^ ζ
    let F : ℝ → ℝ := fun S => lam * Real.logb 2 S
    (AdditiveOuter ∧ SMGACPowForm C ∧ SMIPSumForm C I f F ∧ (∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x) ∧
      SMIPSumFormPar C I f F ∧ AxiomI7ZSMMatch I ∧ AxiomI5aSM C I) ∧
    (AdditiveOuter ∧ TickGACPowForm C ∧ TickIPSumForm C I f F ∧ (∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x) ∧
      TickIPSumFormPar C I f F ∧ AxiomI7ZMatch I ∧ AxiomI5aTick C I) := by
  have h1 := smIPSumForm_powIP zero_le_one hlam (one_pos.trans hζ)
  have h2 := smIPSumFormPar_powIP (levelCEndGAC 1) lam ζ
  have h3 := axiomI7ZSMMatch_powIP zero_le_one lam ζ
  have h4 := axiomI5aSM_powIP_pos zero_le_one hlam hζ
  have h5 : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ x ^ ζ := fun _ hx => Real.rpow_nonneg hx.1 ζ
  exact ⟨⟨additiveOuter_holds, smGACPowForm_levelCEndGAC, h1, h5, h2, h3, h4⟩, additiveOuter_holds,
    tickGACPowForm_of_SM smGACPowForm_levelCEndGAC, tickIPSumForm_of_SM h1, h5,
    tickIPSumFormPar_of_SM h2, axiomI7ZMatch_of_SM h3, axiomI5aTick_of_SM h4⟩

/-- **(I7-Zm) is strictly weaker than (I7-Z)** on the Tick domain [proved]: the power
`ld ∑ C^2` meets (I7-Zm) and not (I7-Z).

It has no parameters; the result is the existence of such an individual power. -/
theorem exists_axiomI7ZMatch_not_axiomI7Z : ∃ I : IPObject ℝ, AxiomI7ZMatch I ∧ ¬ AxiomI7Z I := by
  obtain ⟨-, h2, h3, -, -, h6, -⟩ := (z2MatchNonneg_hypotheses one_pos one_lt_two).2
  exact ⟨_, h6, not_axiomI7Z_of_logPowTick (meanForm_of_powForm h2) one_pos two_pos h3.2.2.2.2⟩

/-! ### The claims at the level P are not empty -/

/-- **The power `λ ld ∑ C^ζ` is not zero everywhere**, for `λ ≠ 0` and `ζ > 0`: at a gadget with one
goal that holds and one that is reached surely after one unit of time it is `λ ld (1 + a^(s ζ))`.

* `C`, `I`, `lam`, `ζ`: the capability, the power, the factor and the exponent (implicit)
* `hC`: the capability has the power form on the Tick domain
* `hlam`, `hζ`: `lam ≠ 0` and `0 < ζ`
* `hI`: `I = lam * ld ∑ C ^ ζ` on every realised list of capabilities

The result is such a start state of an admissible situation with one counted human. -/
theorem exists_ipv_ne_zero {C : GACObject ℝ} {I : IPObject ℝ} (hC : TickGACPowForm C) {lam ζ : ℝ}
    (hlam : lam ≠ 0) (hζ : 0 < ζ) (hI : ∀ (m : Multiset ℝ) (v : ℝ), TickIPAt C I m v →
      v = lam * Real.logb 2 (m.map fun a => a ^ ζ).sum) :
    ∃ (σ : TickSit ℝ) (h : σ.S.M) (x : σ.X), σ.Adm ∧ σ.humans = [h] ∧ σ.start x = true ∧
      σ.ipv I h x ≠ 0 := by
  obtain ⟨s, a, hs, ha, ha1, hform⟩ := hC
  obtain ⟨⟨hA₁, -, -⟩, e1, -, -⟩ := pair_values (f := fun c => c ^ ζ)
    (F := fun S => lam * Real.logb 2 S) (G := fun q => q ^ s) ha hform hI
    (Real.zero_rpow hs.ne') (Real.zero_rpow hζ.ne') 1 1 0 true 1 1 le_rfl
    ⟨zero_le_one, le_rfl⟩ ⟨zero_le_one, le_rfl⟩ (Or.inl rfl)
  refine ⟨_, Mv.human, St.start, hA₁, rfl, rfl, ?_⟩
  rw [e1]
  simp only [Nat.cast_one, one_mul, mul_one, Real.one_rpow]
  have hp : 0 < (a ^ s) ^ ζ := Real.rpow_pos_of_pos (Real.rpow_pos_of_pos ha s) ζ
  exact mul_ne_zero hlam (Real.logb_pos one_lt_two (by linarith)).ne'

/-- **The hypotheses of `SMP8ZMatch` and those of `TickP8ZMatch` hold together, with an aggregate
that is not zero** [proved]: for all `λ > 0` and `ζ > 1` by the capability `levelCEndGAC 1`, the
power `I = λ ld ∑ C^ζ`, the aggregate `P = ∑ I` and `Ψ y = y`.

* `lam`, `ζ`: the factor and the exponent (implicit)
* `hlam`, `hζ`: `0 < lam` and `1 < ζ`

The result is the two conjunctions of the hypotheses, each in the order of its claim, and a start
state of a situation of the Tick domain at which the aggregate is not 0. -/
theorem p8ZMatch_hypotheses {lam ζ : ℝ} (hlam : 0 < lam) (hζ : 1 < ζ) :
    let C := levelCEndGAC 1
    let I := powIP C lam ζ
    let P := sumOfIP I
    (SMGACPowForm C ∧ SMIPPaperForm C I ∧
      (∀ (σ : SemiMarkovSit ℝ) (h : σ.S.M) (x : σ.X), σ.Adm → σ.Unit → σ.humans = [h] →
        σ.start x = true → σ.ppv P x = id (σ.ipv I h x)) ∧ SMPPOfIPPar I P id ∧
      AxiomI7ZSMMatch I ∧ AxiomP8ZSMMatch P ∧ ContinuousOn (id : ℝ → ℝ) univ) ∧
    (TickGACPowForm C ∧ TickIPPaperForm C I ∧
      (∀ (σ : TickSit ℝ) (h : σ.S.M) (x : σ.X), σ.Adm → σ.humans = [h] → σ.start x = true →
        σ.ppv P x = id (σ.ipv I h x)) ∧ TickPPOfIPPar I P id ∧
      AxiomI7ZMatch I ∧ AxiomP8ZMatch P ∧ ContinuousOn (id : ℝ → ℝ) univ) ∧
    ∃ (σ : TickSit ℝ) (h : σ.S.M) (x : σ.X), σ.Adm ∧ σ.humans = [h] ∧ σ.start x = true ∧
      σ.ppv P x ≠ 0 := by
  have hF := smIPSumForm_powIP zero_le_one hlam (one_pos.trans hζ)
  have h7 := axiomI7ZSMMatch_powIP zero_le_one lam ζ
  have h8 := axiomP8ZSMMatch_sumOfIP h7
  have hC := tickGACPowForm_of_SM smGACPowForm_levelCEndGAC
  have hP : ∀ (σ : TickSit ℝ) (h : σ.S.M) (x : σ.X), σ.Adm → σ.humans = [h] →
      σ.ppv (sumOfIP (powIP (levelCEndGAC 1) lam ζ)) x = σ.ipv (powIP (levelCEndGAC 1) lam ζ) h x :=
    fun σ _ x hA hh =>
      ppv_sumOfIP _ (σ := (levelCTimedOf σ).toSemiMarkovSit) (levelCTimedOf_adm hA).1 hh x
  refine ⟨⟨smGACPowForm_levelCEndGAC, ⟨lam, ζ, hlam, hζ, hF.2.2.2.2⟩,
    fun σ h x hA _ hh _ => ppv_sumOfIP _ hA hh x, fun σ₁ σ₂ μ κ h x₁ r _ _ _ hA _ _ hh _ =>
      ppv_sumOfIP _ (σ := (σ₁.par σ₂ μ κ).toSemiMarkovSit) hA.1 hh (x₁, r, .fresh),
    h7, h8, continuousOn_id⟩, ⟨hC, ⟨lam, ζ, hlam, hζ, (tickIPSumForm_of_SM hF).2.2.2.2⟩,
    fun σ h x hA hh _ => hP σ h x hA hh, fun σ₁ σ₂ μ κ h x₁ r _ _ hA hh _ =>
      ppv_sumOfIP _ (σ := ((levelCTimedOf σ₁).par (levelCTimedOf σ₂) μ κ).toSemiMarkovSit)
        (levelCTimedOf_parAdm hA).1 hh (x₁, r, .fresh),
    axiomI7ZMatch_of_SM h7, axiomP8ZMatch_of_SM h8, continuousOn_id⟩, ?_⟩
  obtain ⟨σ, h, x, hA, hh, hx, hne⟩ := exists_ipv_ne_zero hC hlam.ne' (one_pos.trans hζ)
    (tickIPSumForm_of_SM hF).2.2.2.2
  exact ⟨σ, h, x, hA, hh, hx, (hP σ h x hA hh).trans_ne hne⟩

end SafeAgents

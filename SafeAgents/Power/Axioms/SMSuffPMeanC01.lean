import SafeAgents.Power.Axioms.SMSuffPMean
import SafeAgents.Power.Axioms.SMIPC01Tame

/-!
# The hypotheses of the log-mean form with (C01) are met together

The hypotheses of `SMFirstTheoremPMeanC01` and `SMFirstTheoremPMeanNonnegC01` are met together
(`SMPMeanC01.exists_axiomsPMeanC01`), by the capability `tameC (levelCEndGAC 1)` of
`SafeAgents/Power/Axioms/SMIPC01Tame.lean`, which meets (C01), the power
`smLdSumIP (tameC (levelCEndGAC 1)) 1` and the aggregate `smLogMeanPP` of it with `κ = ξ = 1`:

* on the realised profiles, which list the goals without repetitions, the power is `logSumI` of
  the capability (`SMPMeanC01.smIPAt_smLdSumIP_one`), which meets (I1a) to (I4b) with (C2a) and
  (C01) (`SMIPC01.shape_logSumI`);
* where the time is in the state, `tameC` is `levelCEndGAC 1` (`SMIPC01.capv_tameC`), so the
  power and the aggregate are those of `exists_axiomsPMean` on the timed part, and (I7-S) and
  (P5-S), which read timed situations only, pass (`SMPMeanC01.axiomI7SSM_tameC`,
  `SMPMeanC01.axiomP5SSM_tameC`);
* the other readings of the aggregate hold for every power (`smLogMeanPP_axiomsP`,
  `smLogMeanPP_axiomP8S`).
-/

namespace SafeAgents

namespace SMPMeanC01

open SMLeak SMIPC01

/-! ### The power on the realised profiles -/

open Classical in
/-- **On a listed goal set without repetitions, `smLdSumIP C 1` is `logSumI C`**: both are the
binary logarithm of the sum of the capabilities of the listed goals.

* `σ`: the situation
* `C`: the capability object
* `h`: the human (implicit)
* `goals`, `tg`, `vol`: the listed goals, their sets of states and volumes (implicit)
* `hL`: the goal set of `h` is `GoalSet.listed goals tg vol`
* `hnd`: `goals` has no repetitions
* `x`: the state

The result is `σ.ipv (smLdSumIP C 1) h x = σ.ipv (logSumI C) h x`. -/
theorem ipv_smLdSumIP_one (σ : SemiMarkovSit ℝ) (C : GACObject ℝ) {h : σ.S.M}
    {goals : List σ.Γ} {tg : σ.Γ → σ.X → Bool} {vol : σ.Γ → ℝ}
    (hL : σ.H.goals h = GoalSet.listed goals tg vol) (hnd : goals.Nodup) (x : σ.X) :
    σ.ipv (smLdSumIP C 1) h x = σ.ipv (logSumI C) h x := by
  rw [σ.ipv_smLdSumIP C 1 hL x, one_mul, List.sum_toFinset _ hnd]
  show _ = Real.logb 2 ((goalList (σ.H.goals h)).map fun g => C.val σ.W σ.H σ.π h g x).sum
  have e := congrArg Multiset.sum
    (goalList_map (tg := tg) (vol := vol) hnd fun g => C.val σ.W σ.H σ.π h g x)
  rw [Multiset.sum_coe, Multiset.sum_coe] at e
  rw [hL, e]
  rfl

/-- **The realised profiles of `smLdSumIP C 1` are those of `logSumI C`**: a realised profile
lists the goals without repetitions (`ipv_smLdSumIP_one`).

* `C`: the capability object

The result is `SMIPAt C (smLdSumIP C 1) = SMIPAt C (logSumI C)`. -/
theorem smIPAt_smLdSumIP_one (C : GACObject ℝ) :
    SMIPAt C (smLdSumIP C 1) = SMIPAt C (logSumI C) := by
  funext m v
  apply propext
  constructor
  · rintro ⟨σ, h, x, goals, tg, vol, hA, hh, hL, hnd, hx, hm, rfl⟩
    exact ⟨σ, h, x, goals, tg, vol, hA, hh, hL, hnd, hx, hm,
      (ipv_smLdSumIP_one σ C hL hnd x).symm⟩
  · rintro ⟨σ, h, x, goals, tg, vol, hA, hh, hL, hnd, hx, hm, rfl⟩
    exact ⟨σ, h, x, goals, tg, vol, hA, hh, hL, hnd, hx, hm, ipv_smLdSumIP_one σ C hL hnd x⟩

/-! ### Where the time is in the state -/

/-- **Where the time is in the state, the power of `tameC C₀` is that of `C₀`**
(`capv_tameC`).

* `C₀`: the capability object on the timed part
* `lam`: the factor `λ`
* `σ`: the situation
* `hT`: the time is in the state of `σ`
* `h`: the human
* `x`: the state

The result is `σ.ipv (smLdSumIP (tameC C₀) λ) h x = σ.ipv (smLdSumIP C₀ λ) h x`. -/
theorem ipv_smLdSumIP_tameC (C₀ : GACObject ℝ) (lam : ℝ) (σ : SemiMarkovSit ℝ)
    (hT : Timeable σ.W) (h : σ.S.M) (x : σ.X) :
    σ.ipv (smLdSumIP (tameC C₀) lam) h x = σ.ipv (smLdSumIP C₀ lam) h x := by
  show lam * Real.logb 2 (∑ᶠ g ∈ {g | (σ.H.goals h).carrier g},
      (tameC C₀).val σ.W σ.H σ.π h g x) =
    lam * Real.logb 2 (∑ᶠ g ∈ {g | (σ.H.goals h).carrier g}, C₀.val σ.W σ.H σ.π h g x)
  simp only [show ∀ g, (tameC C₀).val σ.W σ.H σ.π h g x = C₀.val σ.W σ.H σ.π h g x from
    fun g => capv_tameC C₀ σ hT h g x]

/-- **Where the time is in the state, the log-mean aggregate of the power of `tameC C₀` is that
of `C₀`** (`ipv_smLdSumIP_tameC`).

* `C₀`: the capability object on the timed part
* `lam`: the factor `λ`
* `κ`, `ξ`: the factors of the aggregate
* `σ`: the situation
* `hT`: the time is in the state of `σ`
* `x`: the state

The result is the equality of the two aggregates at `x`. -/
theorem ppv_smLogMeanPP_tameC (C₀ : GACObject ℝ) (lam κ ξ : ℝ) (σ : SemiMarkovSit ℝ)
    (hT : Timeable σ.W) (x : σ.X) :
    σ.ppv (smLogMeanPP (smLdSumIP (tameC C₀) lam) κ ξ) x
      = σ.ppv (smLogMeanPP (smLdSumIP C₀ lam) κ ξ) x := by
  rw [SemiMarkovSit.ppv_smLogMeanPP, SemiMarkovSit.ppv_smLogMeanPP,
    SemiMarkovSit.ppv_smWLogSumPP, SemiMarkovSit.ppv_smWLogSumPP]
  simp only [ipv_smLdSumIP_tameC C₀ lam σ hT]

/-- **(I7-S) passes to the power of `tameC C₀`**: the three situations it reads are timed.

* `C₀`: the capability object on the timed part (implicit)
* `lam`: the factor `λ` (implicit)
* `h7`: the power of `C₀` meets (I7-S)

The result is `AxiomI7SSM (smLdSumIP (tameC C₀) λ)`. -/
theorem axiomI7SSM_tameC {C₀ : GACObject ℝ} {lam : ℝ} (h7 : AxiomI7SSM (smLdSumIP C₀ lam)) :
    AxiomI7SSM (smLdSumIP (tameC C₀) lam) := by
  intro σ₁ σ₂ μ κ h x₁ x₂ hS hh
  have e₁ := ipv_smLdSumIP_tameC C₀ lam (σ₁.par σ₂ μ κ).toSemiMarkovSit ⟨_, _, hS.2.2.1.2⟩ h
    (x₁, x₂, .fresh)
  rw [e₁, ipv_smLdSumIP_tameC C₀ lam _ ⟨_, _, hS.1.2⟩,
    ipv_smLdSumIP_tameC C₀ lam _ ⟨_, _, hS.2.1.2⟩]
  exact h7 σ₁ σ₂ μ κ h x₁ x₂ hS hh

/-- **(P5-S) passes to the log-mean aggregate of the power of `tameC C₀`**: the situations it
reads are timed.

* `C₀`: the capability object on the timed part (implicit)
* `lam`: the factor `λ` (implicit)
* `κ`, `ξ`: the factors of the aggregate (implicit)
* `h5`: the aggregate of the power of `C₀` meets (P5-S)

The result is `AxiomP5SSM (smLogMeanPP (smLdSumIP (tameC C₀) λ) κ ξ)`. -/
theorem axiomP5SSM_tameC {C₀ : GACObject ℝ} {lam κ ξ : ℝ}
    (h5 : AxiomP5SSM (smLogMeanPP (smLdSumIP C₀ lam) κ ξ)) :
    AxiomP5SSM (smLogMeanPP (smLdSumIP (tameC C₀) lam) κ ξ) := by
  intro σ₁ σ₂ μ κm x₁ x₁' x₂ x₂' k hP hP' hU₁ hU₂ hne hk hk' hlt
  rw [ppv_smLogMeanPP_tameC C₀ lam κ ξ _ ⟨_, _, hP.1.2⟩,
    ppv_smLogMeanPP_tameC C₀ lam κ ξ _ ⟨_, _, hP.1.2⟩] at hlt
  have e₁ := ppv_smLogMeanPP_tameC C₀ lam κ ξ (σ₁.par σ₂ μ κm).toSemiMarkovSit
    ⟨_, _, hP.2.2.1.2⟩ (x₁, x₂, .fresh)
  have e₂ := ppv_smLogMeanPP_tameC C₀ lam κ ξ (σ₁.par σ₂ μ κm).toSemiMarkovSit
    ⟨_, _, hP.2.2.1.2⟩ (x₁', x₂', .fresh)
  rw [e₁, e₂]
  exact h5 σ₁ σ₂ μ κm x₁ x₁' x₂ x₂' k hP hP' hU₁ hU₂ hne hk hk' hlt

/-! ### The hypotheses are met together -/

/-- **The hypotheses of the log-mean form with (C01) are met together**: by
`tameC (levelCEndGAC 1)`, `smLdSumIP (tameC (levelCEndGAC 1)) 1` and
`smLogMeanPP (smLdSumIP (tameC (levelCEndGAC 1)) 1) 1 1`, with (P7a) with a witness `x₁ ≥ 0`,
which gives (P7a) (`axiomP7aSM_of_nonneg`), so the hypotheses of `SMFirstTheoremPMeanC01` and
of `SMFirstTheoremPMeanNonnegC01`.

It has no parameters; the result is the existence of `C`, `I` and `P` that meet the level C,
(C01), (I1a) to (I4b), (I7-S), (P1a), (P2a), (P8-S), (P1b), (P3a), (P5-S) and (P7a) with
`x₁ ≥ 0`. -/
theorem exists_axiomsPMeanC01 : ∃ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ),
    AxiomC1cSM C ∧ AxiomC2aSM C ∧ AxiomC3tSM C ∧ AxiomC4tSMEnd C ∧ AxiomC5aSMEnd C ∧
    AxiomC01SM C ∧
    AxiomI1aSM C I ∧ AxiomI2aSM C I ∧ AxiomI3aSM C I ∧ AxiomI4bSM C I ∧ AxiomI7SSM I ∧
    AxiomP1aSM I P ∧ AxiomP2aSM I P ∧ AxiomP8SSM P ∧ AxiomP1bSM I P ∧ AxiomP3aSM I P ∧
    AxiomP5SSM P ∧ AxiomP7aNonnegSM I P := by
  have h1 := levelCEndGAC_axiomC1cSM 1
  have h2 := levelCEndGAC_axiomC2aSM (ω := 1) zero_le_one
  have h3 := levelCEndGAC_axiomC3tSM (ω := 1) one_pos
  have h4 := levelCEndGAC_axiomC4tSMEnd (ω := 1) zero_le_one
  have h5 := levelCEndGAC_axiomC5aSMEnd (ω := 1) zero_le_one
  have h01 := axiomC01SM_tameC h1 h2 h3 h4 h5
  have hS := shape_logSumI (axiomC2aSM_tameC h2) h01
  have hm : StrictMonoOn (id : ℝ → ℝ) (Set.Icc 0 1) := fun _ _ _ _ h => h
  have e := smIPAt_smLdSumIP_one (tameC (levelCEndGAC 1))
  have i1 : AxiomI1aSM (tameC (levelCEndGAC 1)) (smLdSumIP (tameC (levelCEndGAC 1)) 1) := by
    rw [AxiomI1aSM, e]
    exact axiomI1aSM_of_shape hS
  have i2 : AxiomI2aSM (tameC (levelCEndGAC 1)) (smLdSumIP (tameC (levelCEndGAC 1)) 1) := by
    rw [AxiomI2aSM, e]
    exact axiomI2aSM_of_shape hS one_pos hm continuousOn_id rfl rfl
  have i3 : AxiomI3aSM (tameC (levelCEndGAC 1)) (smLdSumIP (tameC (levelCEndGAC 1)) 1) := by
    rw [AxiomI3aSM, e]
    exact axiomI3aSM_of_shape hS one_pos hm rfl
  have i4 : AxiomI4bSM (tameC (levelCEndGAC 1)) (smLdSumIP (tameC (levelCEndGAC 1)) 1) := by
    rw [AxiomI4bSM, e]
    exact axiomI4bSM_of_shape hS rfl
  have i7 : AxiomI7SSM (smLdSumIP (tameC (levelCEndGAC 1)) 1) :=
    axiomI7SSM_tameC (smLdSumIP_axiomI7S zero_le_one)
  obtain ⟨p1, p2, p3, p1b, p7⟩ := smLogMeanPP_axiomsP
    (I := smLdSumIP (tameC (levelCEndGAC 1)) 1) (κ := 1) (ξ := 1) one_pos one_pos
  exact ⟨tameC (levelCEndGAC 1), smLdSumIP (tameC (levelCEndGAC 1)) 1,
    smLogMeanPP (smLdSumIP (tameC (levelCEndGAC 1)) 1) 1 1, axiomC1cSM_tameC h1,
    axiomC2aSM_tameC h2, axiomC3tSM_tameC h3, axiomC4tSMEnd_tameC h4, axiomC5aSMEnd_tameC h5,
    h01, i1, i2, i3, i4, i7, p1, p2, smLogMeanPP_axiomP8S i7, p1b, p3,
    axiomP5SSM_tameC (smLogMeanPP_axiomP5S zero_le_one), p7⟩

end SMPMeanC01

end SafeAgents

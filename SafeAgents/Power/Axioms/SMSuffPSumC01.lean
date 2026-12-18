import SafeAgents.Power.Axioms.SMSuffP4Plain
import SafeAgents.Power.Axioms.SMSuffPMeanC01

/-!
# The hypotheses of the sum forms with (C01) are met together

The hypotheses of `SMFirstTheoremPSumC01` and `SMFirstTheoremPWeightedScaleC01` are met together
(`SMPSumC01.exists_axiomsPSumC01`, `SMPSumC01.exists_axiomsPWScaleC01`), by the capability
`SMPSumC01.fitC (levelCEndGAC 1)`, the power `smLdSumIP` of it with the factor 1 and the
aggregate `smWLogSumPP` of that with `κ = ξ = 1`.

`fitC C₀` is `C₀` where the time is in the state (`SMLeak.Timeable`), as `SMIPC01.tameC C₀`,
and elsewhere `SMPSumC01.fit`: where the probability of the goal is positive, the value of `C₀`
if it lies in `(0, 1]`, else the probability capped at 1; 0 elsewhere. So it meets the level C
and (C01) as `tameC C₀` does. The value `C₀` is kept where it lies in `(0, 1]` so that at the
start states of an admissible situation `fitC C₀` is `fit` whether or not the time is in the
state (`SMPSumC01.capv_fitC_start`): where it is, `C₀` lies in `[0, 1]` and is 0 exactly where
the probability is (`capv_mem_Icc_of_axioms`, (C2a)). Adding a human keeps both the
probability and the capability of `levelCEndGAC 1` of an old human's goal (`SMP4.cap_old`, with
the weights 1 and the discount weights), so it keeps `fit` and the powers
(`SMPSumC01.ipv_old_fitC`), and the aggregate meets plain (P4a)
(`SMPSumC01.axiomP4aSM_smWLogSumPP_of_old`). The rest is as for `tameC`
(`SafeAgents/Power/Axioms/SMSuffPMeanC01.lean`): on the realised profiles the power is
`logSumI` of the capability, and (I7-S) and (P5-SC) read timed situations only.
-/

namespace SafeAgents

namespace SMPSumC01

open SMLeak SMIPC01

/-! ### The capability fitted to `[0, 1]` -/

section Fit

variable {S : GameSig} {Γ A X : Type} (C₀ : GACObject ℝ) (W : WorldModel S X ℝ)
  (H : HumanModel S (GoalSet Γ A X ℝ) A X ℝ) (π : Profile S ℝ) (h : S.M) (g : Γ) (x : X)

/-- **the capability fitted to `[0, 1]`**: where the probability of the goal is positive, the
value of `C₀` if it lies in `(0, 1]`, else the probability capped at 1; 0 elsewhere.

* `S`, `Γ`, `A`, `X`: the signature, the goal labels, the aims and the states (implicit)
* `C₀`: the capability object
* `W`: the world model over ℝ
* `H`: the record
* `π`: the robot's profile
* `h`: the human
* `g`: the goal
* `x`: the state

The result is a real number. -/
noncomputable def fit : ℝ :=
  if 0 < prob W H π h g x then
    (if 0 < C₀.val W H π h g x ∧ C₀.val W H π h g x ≤ 1 then C₀.val W H π h g x
      else min (prob W H π h g x) 1)
  else 0

/-- `fit` is 0 exactly where the probability is not positive.

* `S`, `Γ`, `A`, `X`: the signature, the goal labels, the aims and the states (implicit)
* `C₀`: the capability object
* `W`: the world model
* `H`: the record
* `π`: the robot's profile
* `h`: the human
* `g`: the goal
* `x`: the state

The result is `fit C₀ W H π h g x = 0 ↔ ¬ 0 < prob W H π h g x`. -/
theorem fit_eq_zero_iff : fit C₀ W H π h g x = 0 ↔ ¬ 0 < prob W H π h g x := by
  unfold fit
  split_ifs with h1 h2
  · exact ⟨fun e => absurd e h2.1.ne', fun e => absurd h1 e⟩
  · exact ⟨fun e => absurd e (lt_min h1 one_pos).ne', fun e => absurd h1 e⟩
  · exact ⟨fun _ => h1, fun _ => rfl⟩

/-- `fit` lies in `[0, 1]`.

* `S`, `Γ`, `A`, `X`: the signature, the goal labels, the aims and the states (implicit)
* `C₀`: the capability object
* `W`: the world model
* `H`: the record
* `π`: the robot's profile
* `h`: the human
* `g`: the goal
* `x`: the state

The result is `fit C₀ W H π h g x ∈ [0, 1]`. -/
theorem fit_mem : fit C₀ W H π h g x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold fit
  split_ifs with h1 h2
  · exact ⟨h2.1.le, h2.2⟩
  · exact ⟨(lt_min h1 one_pos).le, min_le_right _ _⟩
  · exact ⟨le_rfl, zero_le_one⟩

end Fit

open Classical in
/-- **the fitted capability object**: `C₀` where the time is in the state (`Timeable`), `fit`
elsewhere.

* `C₀`: the capability object on the timed part

The result is an object of the capability over ℝ. -/
noncomputable def fitC (C₀ : GACObject ℝ) : GACObject ℝ where
  rule := C₀.rule
  val := fun {_ _ _ _} W H π h g x =>
    if Timeable W then C₀.val W H π h g x else fit C₀ W H π h g x

/-- Where the time is in the state, `fitC C₀` has the capabilities of `C₀`.

* `C₀`: the capability object on the timed part
* `σ`: the situation
* `hT`: the time is in the state of `σ`
* `h`: the human
* `g`: the goal
* `x`: the state

The result is `σ.capv (fitC C₀) h g x = σ.capv C₀ h g x`. -/
theorem capv_fitC (C₀ : GACObject ℝ) (σ : SemiMarkovSit ℝ) (hT : Timeable σ.W) (h : σ.S.M)
    (g : σ.Γ) (x : σ.X) : σ.capv (fitC C₀) h g x = σ.capv C₀ h g x :=
  ite_eq_left hT

/-- Where no time is in the state, `fitC C₀` is `fit`.

* `C₀`: the capability object on the timed part
* `σ`: the situation
* `hT`: no time is in the state of `σ`
* `h`: the human
* `g`: the goal
* `x`: the state

The result is `σ.capv (fitC C₀) h g x = fit C₀ σ.W σ.H σ.π h g x`. -/
theorem capv_fitC_of_not (C₀ : GACObject ℝ) (σ : SemiMarkovSit ℝ) (hT : ¬ Timeable σ.W)
    (h : σ.S.M) (g : σ.Γ) (x : σ.X) : σ.capv (fitC C₀) h g x = fit C₀ σ.W σ.H σ.π h g x :=
  ite_eq_right hT

/-! ### The level C and (C01) -/

/-- **(C1c) passes to `fitC`**.

* `C₀`: the capability object on the timed part (implicit)
* `h1`: `C₀` meets (C1c) on the timed part

The result is `AxiomC1cSM (fitC C₀)`. -/
theorem axiomC1cSM_fitC {C₀ : GACObject ℝ} (h1 : AxiomC1cSM C₀) : AxiomC1cSM (fitC C₀) := by
  intro σ₁ h₁ g₁ x₁ σ₂ h₂ g₂ x₂ hA₁ hA₂ hg₁ hg₂ hs₁ hs₂ hL
  rw [capv_fitC C₀ _ ⟨_, _, hA₁.2⟩, capv_fitC C₀ _ ⟨_, _, hA₂.2⟩]
  exact h1 σ₁ h₁ g₁ x₁ σ₂ h₂ g₂ x₂ hA₁ hA₂ hg₁ hg₂ hs₁ hs₂ hL

/-- **(C2a) passes to `fitC`**: where no time is in the state, `fit` is 0 exactly where the
probability is not positive.

* `C₀`: the capability object on the timed part (implicit)
* `h2`: `C₀` meets (C2a)

The result is `AxiomC2aSM (fitC C₀)`. -/
theorem axiomC2aSM_fitC {C₀ : GACObject ℝ} (h2 : AxiomC2aSM C₀) : AxiomC2aSM (fitC C₀) := by
  intro σ h g x hA hg hx
  by_cases hT : Timeable σ.W
  · rw [capv_fitC C₀ σ hT]
    exact h2 σ h g x hA hg hx
  · rw [capv_fitC_of_not C₀ σ hT]
    exact fit_eq_zero_iff _ _ _ _ _ _ _

/-- **(C3-t) passes to `fitC`**.

* `C₀`: the capability object on the timed part (implicit)
* `h3`: `C₀` meets (C3-t) on the timed part

The result is `AxiomC3tSM (fitC C₀)`. -/
theorem axiomC3tSM_fitC {C₀ : GACObject ℝ} (h3 : AxiomC3tSM C₀) : AxiomC3tSM (fitC C₀) := by
  intro σ h g x hA hg hx
  rw [capv_fitC C₀ _ ⟨_, _, hA.2⟩]
  exact h3 σ h g x hA hg hx

/-- **The steps read at the end of the event are those of `C₀`**.

* `C₀`: the capability object on the timed part
* `d`: the duration
* `ℓ`: the law of the next capability
* `c`: the capability

The result is `SMGACStepEnd (fitC C₀) d ℓ c ↔ SMGACStepEnd C₀ d ℓ c`. -/
theorem smGACStepEnd_fitC (C₀ : GACObject ℝ) (d : ℝ) (ℓ : Meas ℝ ℝ) (c : ℝ) :
    SMGACStepEnd (fitC C₀) d ℓ c ↔ SMGACStepEnd C₀ d ℓ c := by
  constructor
  · rintro ⟨σ, h, g, x, hA, hg, hs, hTg, hnt, hd, hℓ, hc⟩
    have e : σ.capv (fitC C₀) h g = σ.capv C₀ h g := funext (capv_fitC C₀ _ ⟨_, _, hA.2⟩ h g)
    rw [e] at hℓ hc
    exact ⟨σ, h, g, x, hA, hg, hs, hTg, hnt, hd, hℓ, hc⟩
  · rintro ⟨σ, h, g, x, hA, hg, hs, hTg, hnt, hd, hℓ, hc⟩
    have e : σ.capv (fitC C₀) h g = σ.capv C₀ h g := funext (capv_fitC C₀ _ ⟨_, _, hA.2⟩ h g)
    refine ⟨σ, h, g, x, hA, hg, hs, hTg, hnt, hd, ?_, ?_⟩
    · rw [e]
      exact hℓ
    · rw [e]
      exact hc

/-- **(C4-t) read at the end of the event passes to `fitC`**.

* `C₀`: the capability object on the timed part (implicit)
* `h4`: `C₀` meets it

The result is `AxiomC4tSMEnd (fitC C₀)`. -/
theorem axiomC4tSMEnd_fitC {C₀ : GACObject ℝ} (h4 : AxiomC4tSMEnd C₀) :
    AxiomC4tSMEnd (fitC C₀) := by
  simpa only [AxiomC4tSMEnd, smGACStepEnd_fitC] using h4

/-- **(C5a) read at the end of the event passes to `fitC`**.

* `C₀`: the capability object on the timed part (implicit)
* `h5`: `C₀` meets it

The result is `AxiomC5aSMEnd (fitC C₀)`. -/
theorem axiomC5aSMEnd_fitC {C₀ : GACObject ℝ} (h5 : AxiomC5aSMEnd C₀) :
    AxiomC5aSMEnd (fitC C₀) := by
  simpa only [AxiomC5aSMEnd, smGACStepEnd_fitC] using h5

/-- **`fitC C₀` meets (C01)** if `C₀` meets the level C: where the time is in the state the
situation is a timed one (`capv_mem_Icc_of_axioms`), elsewhere `fit` lies in `[0, 1]`.

* `C₀`: the capability object on the timed part (implicit)
* `h1`, `h2`, `h3`, `h4`, `h5`: `C₀` meets (C1c), (C2a), (C3-t), (C4-t) and (C5a), read at the
  end of the event

The result is `AxiomC01SM (fitC C₀)`. -/
theorem axiomC01SM_fitC {C₀ : GACObject ℝ} (h1 : AxiomC1cSM C₀) (h2 : AxiomC2aSM C₀)
    (h3 : AxiomC3tSM C₀) (h4 : AxiomC4tSMEnd C₀) (h5 : AxiomC5aSMEnd C₀) :
    AxiomC01SM (fitC C₀) := by
  intro σ h g x hA hg hx
  by_cases hT : Timeable σ.W
  · rw [capv_fitC C₀ σ hT]
    obtain ⟨t, τ, hTim⟩ := hT
    exact capv_mem_Icc_of_axioms h1 h2 h3 h4 h5
      ({ toSemiMarkovSit := σ, t := t, τ := τ } : TimedSit ℝ) h g x ⟨hA, hTim⟩ hg hx
  · rw [capv_fitC_of_not C₀ σ hT]
    exact fit_mem _ _ _ _ _ _ _

/-- **At a start state of an admissible situation `fitC C₀` is `fit`**, whether or not the time
is in the state: where it is, `C₀` lies in `[0, 1]` (`capv_mem_Icc_of_axioms`) and is 0 exactly
where the probability is not positive ((C2a)), so `fit` is `C₀` there.

* `C₀`: the capability object on the timed part (implicit)
* `h1`, `h2`, `h3`, `h4`, `h5`: `C₀` meets (C1c), (C2a), (C3-t), (C4-t) and (C5a), read at the
  end of the event
* `σ`: the situation
* `h`: the human (implicit)
* `g`: the goal (implicit)
* `x`: the state (implicit)
* `hA`: `σ` is admissible
* `hg`: `g` is a goal of the counted human `h`
* `hx`: `x` is a start state

The result is `σ.capv (fitC C₀) h g x = fit C₀ σ.W σ.H σ.π h g x`. -/
theorem capv_fitC_start {C₀ : GACObject ℝ} (h1 : AxiomC1cSM C₀) (h2 : AxiomC2aSM C₀)
    (h3 : AxiomC3tSM C₀) (h4 : AxiomC4tSMEnd C₀) (h5 : AxiomC5aSMEnd C₀) (σ : SemiMarkovSit ℝ)
    {h : σ.S.M} {g : σ.Γ} {x : σ.X} (hA : σ.Adm) (hg : σ.IsGoal h g)
    (hx : σ.start x = true) : σ.capv (fitC C₀) h g x = fit C₀ σ.W σ.H σ.π h g x := by
  by_cases hT : Timeable σ.W
  · rw [capv_fitC C₀ σ hT]
    obtain ⟨t, τ, hTim⟩ := hT
    have hI : σ.capv C₀ h g x ∈ Set.Icc (0 : ℝ) 1 := capv_mem_Icc_of_axioms h1 h2 h3 h4 h5
      ({ toSemiMarkovSit := σ, t := t, τ := τ } : TimedSit ℝ) h g x ⟨hA, hTim⟩ hg hx
    have hz := h2 σ h g x hA hg hx
    unfold fit
    split_ifs with hp hc
    · rfl
    · exact (hc ⟨lt_of_le_of_ne hI.1 fun e => hz.1 e.symm hp, hI.2⟩).elim
    · exact hz.2 hp
  · exact capv_fitC_of_not C₀ σ hT h g x

/-! ### Where the time is in the state -/

/-- **Where the time is in the state, the power of `fitC C₀` is that of `C₀`** (`capv_fitC`).

* `C₀`: the capability object on the timed part
* `lam`: the factor `λ`
* `σ`: the situation
* `hT`: the time is in the state of `σ`
* `h`: the human
* `x`: the state

The result is `σ.ipv (smLdSumIP (fitC C₀) λ) h x = σ.ipv (smLdSumIP C₀ λ) h x`. -/
theorem ipv_smLdSumIP_fitC (C₀ : GACObject ℝ) (lam : ℝ) (σ : SemiMarkovSit ℝ)
    (hT : Timeable σ.W) (h : σ.S.M) (x : σ.X) :
    σ.ipv (smLdSumIP (fitC C₀) lam) h x = σ.ipv (smLdSumIP C₀ lam) h x := by
  show lam * Real.logb 2 (∑ᶠ g ∈ {g | (σ.H.goals h).carrier g},
      (fitC C₀).val σ.W σ.H σ.π h g x) =
    lam * Real.logb 2 (∑ᶠ g ∈ {g | (σ.H.goals h).carrier g}, C₀.val σ.W σ.H σ.π h g x)
  simp only [show ∀ g, (fitC C₀).val σ.W σ.H σ.π h g x = C₀.val σ.W σ.H σ.π h g x from
    fun g => capv_fitC C₀ σ hT h g x]

/-- **Where the time is in the state, the log-sum aggregate of the power of `fitC C₀` is that
of `C₀`** (`ipv_smLdSumIP_fitC`).

* `C₀`: the capability object on the timed part
* `lam`: the factor `λ`
* `κ`, `ξ`: the factors of the aggregate
* `σ`: the situation
* `hT`: the time is in the state of `σ`
* `x`: the state

The result is the equality of the two aggregates at `x`. -/
theorem ppv_smWLogSumPP_fitC (C₀ : GACObject ℝ) (lam κ ξ : ℝ) (σ : SemiMarkovSit ℝ)
    (hT : Timeable σ.W) (x : σ.X) :
    σ.ppv (smWLogSumPP (smLdSumIP (fitC C₀) lam) κ ξ) x
      = σ.ppv (smWLogSumPP (smLdSumIP C₀ lam) κ ξ) x := by
  rw [SemiMarkovSit.ppv_smWLogSumPP, SemiMarkovSit.ppv_smWLogSumPP]
  simp only [ipv_smLdSumIP_fitC C₀ lam σ hT]

/-- **(I7-S) passes to the power of `fitC C₀`**: the three situations it reads are timed.

* `C₀`: the capability object on the timed part (implicit)
* `lam`: the factor `λ` (implicit)
* `h7`: the power of `C₀` meets (I7-S)

The result is `AxiomI7SSM (smLdSumIP (fitC C₀) λ)`. -/
theorem axiomI7SSM_fitC {C₀ : GACObject ℝ} {lam : ℝ} (h7 : AxiomI7SSM (smLdSumIP C₀ lam)) :
    AxiomI7SSM (smLdSumIP (fitC C₀) lam) := by
  intro σ₁ σ₂ μ κ h x₁ x₂ hS hh
  have e₁ := ipv_smLdSumIP_fitC C₀ lam (σ₁.par σ₂ μ κ).toSemiMarkovSit ⟨_, _, hS.2.2.1.2⟩ h
    (x₁, x₂, .fresh)
  rw [e₁, ipv_smLdSumIP_fitC C₀ lam _ ⟨_, _, hS.1.2⟩,
    ipv_smLdSumIP_fitC C₀ lam _ ⟨_, _, hS.2.1.2⟩]
  exact h7 σ₁ σ₂ μ κ h x₁ x₂ hS hh

/-- **(P5-SC) passes to the log-sum aggregate of the power of `fitC C₀`**: the situations it
reads are timed.

* `C₀`: the capability object on the timed part (implicit)
* `lam`: the factor `λ` (implicit)
* `κ`, `ξ`: the factors of the aggregate (implicit)
* `h5`: the aggregate of the power of `C₀` meets (P5-SC)

The result is `AxiomP5SCSM (smWLogSumPP (smLdSumIP (fitC C₀) λ) κ ξ)`. -/
theorem axiomP5SCSM_fitC {C₀ : GACObject ℝ} {lam κ ξ : ℝ}
    (h5 : AxiomP5SCSM (smWLogSumPP (smLdSumIP C₀ lam) κ ξ)) :
    AxiomP5SCSM (smWLogSumPP (smLdSumIP (fitC C₀) lam) κ ξ) := by
  intro σ₁ σ₂ μ κm x₁ x₂ σ₁' σ₂' μ' κm' x₁' x₂' k hP hU₁ hU₂ hne hP' hU₁' hU₂' hne' hl hk hk'
  have e₁ := ppv_smWLogSumPP_fitC C₀ lam κ ξ (σ₁.par σ₂ μ κm).toSemiMarkovSit
    ⟨_, _, hP.2.2.1.2⟩ (x₁, x₂, .fresh)
  have e₂ := ppv_smWLogSumPP_fitC C₀ lam κ ξ (σ₁'.par σ₂' μ' κm').toSemiMarkovSit
    ⟨_, _, hP'.2.2.1.2⟩ (x₁', x₂', .fresh)
  rw [e₁, e₂, ppv_smWLogSumPP_fitC C₀ lam κ ξ _ ⟨_, _, hP.1.2⟩,
    ppv_smWLogSumPP_fitC C₀ lam κ ξ _ ⟨_, _, hP'.1.2⟩]
  exact h5 σ₁ σ₂ μ κm x₁ x₂ σ₁' σ₂' μ' κm' x₁' x₂' k hP hU₁ hU₂ hne hP' hU₁' hU₂' hne' hl hk hk'

/-! ### Adding a human -/

section Old

variable {n : ℕ} {St Ar Ah Γ Γ' : Type} [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah]

/-- **Adding a human keeps the fitted capability of an old human's goal** at the start of a
round, for `fitC (levelCEndGAC 1)`: it is `fit` there in both situations
(`capv_fitC_start`), and adding a human keeps the probability (`SMP4.cap_old` with the weights
1) and the capability of `levelCEndGAC 1` (`SMP4.cap_old` with the discount weights).

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Γ'`: the number of old humans, the states, the actions, the old
  and the new goal labels (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions
* `M`: the model with `n` humans
* `πr`: the robot's policy
* `πh`: the humans' policies in `M`
* `hA`: the situation of `M` is admissible
* `menu`, `goals'`, `target'`, `cond'`, `joint'`: the data of the new human
* `πh'`: the humans' policies in the model with the new human
* `hA'`: its situation is admissible
* `hK`: the old behaviour is kept (`KeepsOldBehaviour`)
* `h`: the old human
* `g`: the goal label of `h`
* `hg`: `g` is a goal of `h`
* `s`: the state

The result is that the two fitted capabilities at `round s` are equal. -/
theorem capv_fitC_old (M : SemiMarkovModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar)
    (πh : Fin n → St → FinDist ℝ Ah) (hA : (M.sit πr πh).Adm) (menu : St → List Ah)
    (goals' : List Γ') (target' : Γ' → St → Bool)
    (cond' : Fin (n + 1) → Γ ⊕ Γ' → St → FinDist ℝ (List Ah))
    (joint' : St → FinDist ℝ (List Ah)) (πh' : Fin (n + 1) → St → FinDist ℝ Ah)
    (hA' : ((M.addHuman menu goals' target' cond' joint').sit πr πh').Adm)
    (hK : M.toRoundModel.KeepsOldBehaviour goals' cond' joint') (h : Fin n) (g : Γ)
    (hg : g ∈ M.goals h) (s : St) :
    ((M.addHuman menu goals' target' cond' joint').sit πr πh').capv (fitC (levelCEndGAC 1))
        (RoundMover.human h.castSucc) (Sum.inl g) (RoundState.round s)
      = (M.sit πr πh).capv (fitC (levelCEndGAC 1)) (RoundMover.human h) g
          (RoundState.round s) := by
  have h1 := levelCEndGAC_axiomC1cSM 1
  have h2 := levelCEndGAC_axiomC2aSM (ω := 1) zero_le_one
  have h3 := levelCEndGAC_axiomC3tSM (ω := 1) one_pos
  have h4 := levelCEndGAC_axiomC4tSMEnd (ω := 1) zero_le_one
  have h5 := levelCEndGAC_axiomC5aSMEnd (ω := 1) zero_le_one
  have hgoal' : ((M.addHuman menu goals' target' cond' joint').sit πr πh').IsGoal
      (RoundMover.human h.castSucc) (Sum.inl g) := by
    refine ⟨List.mem_map.2 ⟨h.castSucc, List.mem_finRange _, rfl⟩, ?_⟩
    show Sum.inl g ∈ (M.addHuman menu goals' target' cond' joint').goals h.castSucc
    simp [SemiMarkovModel.addHuman, RoundModel.addHuman, hg]
  have hgoal : (M.sit πr πh).IsGoal (RoundMover.human h) g :=
    ⟨List.mem_map.2 ⟨h, List.mem_finRange _, rfl⟩, hg⟩
  have hmarg : ∀ s, M.terminal s = false → ((cond' h.castSucc (Sum.inl g) s).map
      (List.take n)).toFinsupp = (M.cond h g s).toFinsupp := fun s _ => hK.2.1 h g hg s
  have hp : prob ((M.addHuman menu goals' target' cond' joint').sit πr πh').W
      ((M.addHuman menu goals' target' cond' joint').sit πr πh').H
      ((M.addHuman menu goals' target' cond' joint').sit πr πh').π
      (RoundMover.human h.castSucc) (Sum.inl g) (RoundState.round s)
      = prob (M.sit πr πh).W (M.sit πr πh).H (M.sit πr πh).π (RoundMover.human h) g
        (RoundState.round s) :=
    SMP4.cap_old M πr πh hA menu goals' target' cond' joint' πh' hA' (fun _ => 1) rfl h g hg
      hmarg s
  have hc : (levelCEndGAC 1).val ((M.addHuman menu goals' target' cond' joint').sit πr πh').W
      ((M.addHuman menu goals' target' cond' joint').sit πr πh').H
      ((M.addHuman menu goals' target' cond' joint').sit πr πh').π
      (RoundMover.human h.castSucc) (Sum.inl g) (RoundState.round s)
      = (levelCEndGAC 1).val (M.sit πr πh).W (M.sit πr πh).H (M.sit πr πh).π
        (RoundMover.human h) g (RoundState.round s) :=
    (levelCEnd_capv_start _ hA'.1.starts rfl _ _).trans
      ((SMP4.cap_old M πr πh hA menu goals' target' cond' joint' πh' hA' _
        (levelCEnd_discount_none 1 (expFactor 1)) h g hg hmarg s).trans
        (levelCEnd_capv_start _ hA.1.starts rfl _ _).symm)
  refine (capv_fitC_start h1 h2 h3 h4 h5 _ hA' hgoal' rfl).trans
    (Eq.trans ?_ (capv_fitC_start h1 h2 h3 h4 h5 _ hA hgoal rfl).symm)
  unfold fit
  rw [hp, hc]

open Classical in
/-- **Adding a human keeps the powers of the old humans** for
`smLdSumIP (fitC (levelCEndGAC 1)) λ`: as `SMP4.ipv_old`, with `capv_fitC_old`.

* `lam`: the factor `λ` (implicit)
* `n`, `St`, `Ar`, `Ah`, `Γ`, `Γ'`: the number of old humans, the states, the actions, the old
  and the new goal labels (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions
* `M`: the model with `n` humans
* `πr`: the robot's policy
* `πh`: the humans' policies in `M`
* `hA`: the situation of `M` is admissible
* `menu`, `goals'`, `target'`, `cond'`, `joint'`: the data of the new human
* `πh'`: the humans' policies in the model with the new human
* `hA'`: its situation is admissible
* `hK`: the old behaviour is kept (`KeepsOldBehaviour`)
* `h`: the old human
* `s`: the state of the model

The result is that the power of `h` at `round s` is the same in the two situations. -/
theorem ipv_old_fitC {lam : ℝ} (M : SemiMarkovModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar)
    (πh : Fin n → St → FinDist ℝ Ah) (hA : (M.sit πr πh).Adm) (menu : St → List Ah)
    (goals' : List Γ') (target' : Γ' → St → Bool)
    (cond' : Fin (n + 1) → Γ ⊕ Γ' → St → FinDist ℝ (List Ah))
    (joint' : St → FinDist ℝ (List Ah)) (πh' : Fin (n + 1) → St → FinDist ℝ Ah)
    (hA' : ((M.addHuman menu goals' target' cond' joint').sit πr πh').Adm)
    (hK : M.toRoundModel.KeepsOldBehaviour goals' cond' joint') (h : Fin n) (s : St) :
    ((M.addHuman menu goals' target' cond' joint').sit πr πh').ipv
        (smLdSumIP (fitC (levelCEndGAC 1)) lam) (RoundMover.human h.castSucc)
        (RoundState.round s)
      = (M.sit πr πh).ipv (smLdSumIP (fitC (levelCEndGAC 1)) lam) (RoundMover.human h)
          (RoundState.round s) := by
  have hgoals : (M.addHuman menu goals' target' cond' joint').goals h.castSucc
      = (M.goals h).map Sum.inl := by
    simp [SemiMarkovModel.addHuman, RoundModel.addHuman]
  have hL' : ((M.addHuman menu goals' target' cond' joint').sit πr πh').H.goals
      (RoundMover.human h.castSucc) = GoalSet.listed ((M.goals h).map Sum.inl)
        (fun g x => decide (x.stage = 0) &&
          (M.addHuman menu goals' target' cond' joint').target g x.base) fun _ => 1 := by
    show GoalSet.listed ((M.addHuman menu goals' target' cond' joint').goals h.castSucc) _ _ = _
    rw [hgoals]
    rfl
  have hL : (M.sit πr πh).H.goals (RoundMover.human h) = GoalSet.listed (M.goals h)
      (fun g x => decide (x.stage = 0) && M.target g x.base) fun _ => 1 := rfl
  rw [SemiMarkovSit.ipv_smLdSumIP ((M.addHuman menu goals' target' cond' joint').sit πr πh')
      (fitC (levelCEndGAC 1)) lam hL' (RoundState.round s),
    SemiMarkovSit.ipv_smLdSumIP (M.sit πr πh) (fitC (levelCEndGAC 1)) lam hL
      (RoundState.round s)]
  congr 2
  refine (SMP4.sum_toFinset_map_inl (M.goals h) _).trans (Finset.sum_congr rfl fun g hg => ?_)
  exact capv_fitC_old M πr πh hA menu goals' target' cond' joint' πh' hA' hK h g
    (List.mem_toFinset.1 hg) s

end Old

/-! ### (P4a) -/

/-- **(P4a) for the weighted log-sum aggregate of a power that adding a human keeps**, `ξ > 0`:
the proof of `smWLogSumPP_axiomP4aSM`, with the hypothesis `hold` in place of `SMP4.ipv_old`.

* `I`: the individual power object (implicit)
* `κ`, `ξ`: the factors of the form (implicit)
* `hξ`: `0 < ξ`
* `hold`: adding a human keeps the powers of the old humans at the starts of rounds, on all
  models with admissible situations, in which the old behaviour is kept

The result is `AxiomP4aSM I (smWLogSumPP I κ ξ)`. -/
theorem axiomP4aSM_smWLogSumPP_of_old {I : IPObject ℝ} {κ ξ : ℝ} (hξ : 0 < ξ)
    (hold : ∀ {n : ℕ} {St Ar Ah Γ Γ' : Type} [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah]
      (M : SemiMarkovModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar)
      (πh : Fin n → St → FinDist ℝ Ah), (M.sit πr πh).Adm →
      ∀ (menu : St → List Ah) (goals' : List Γ') (target' : Γ' → St → Bool)
        (cond' : Fin (n + 1) → Γ ⊕ Γ' → St → FinDist ℝ (List Ah))
        (joint' : St → FinDist ℝ (List Ah)) (πh' : Fin (n + 1) → St → FinDist ℝ Ah),
        ((M.addHuman menu goals' target' cond' joint').sit πr πh').Adm →
        M.toRoundModel.KeepsOldBehaviour goals' cond' joint' → ∀ (h : Fin n) (s : St),
        ((M.addHuman menu goals' target' cond' joint').sit πr πh').ipv I
            (RoundMover.human h.castSucc) (RoundState.round s)
          = (M.sit πr πh).ipv I (RoundMover.human h) (RoundState.round s)) :
    AxiomP4aSM I (smWLogSumPP I κ ξ) := by
  intro n St Ar Ah Γ _ _ _ M πr πh s hA _ hne ε hε
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 => hne (by subst h0; rfl)
  set S : ℝ := ∑ i : Fin n, (2 : ℝ) ^ (-(ξ * (M.sit πr πh).ipv I
    (RoundMover.human i) (RoundState.round s))) with hSdef
  have hS : 0 < S := Finset.sum_pos (fun i _ => Real.rpow_pos_of_pos two_pos _)
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have e₀ : (M.sit πr πh).ppv (smWLogSumPP I κ ξ) (RoundState.round s) = -κ * Real.logb 2 S :=
    sit_ppv_smWLogSumPP M πr πh _ κ ξ _
  obtain ⟨η, hη, hlog⟩ := Metric.continuousAt_iff.1
    ((firstP_negLogb_continuousOn κ).continuousAt (Ioi_mem_nhds hS)) ε hε
  refine ⟨-Real.logb 2 η / ξ, fun {Γ'} menu goals' target' cond' joint' πh' hA' _ _ hK hB => ?_⟩
  set t : ℝ := (2 : ℝ) ^ (-(ξ * ((M.addHuman menu goals' target' cond' joint').sit πr πh').ipv
    I (RoundMover.human (Fin.last n)) (RoundState.round s))) with htdef
  have ht0 : 0 < t := Real.rpow_pos_of_pos two_pos _
  have ht : t < η := by
    have h1 : -(ξ * ((M.addHuman menu goals' target' cond' joint').sit πr πh').ipv
        I (RoundMover.human (Fin.last n)) (RoundState.round s)) < Real.logb 2 η := by
      have h2 := mul_lt_mul_of_pos_left hB hξ
      rw [mul_div_cancel₀ _ hξ.ne'] at h2
      linarith
    calc t < (2 : ℝ) ^ Real.logb 2 η := Real.rpow_lt_rpow_of_exponent_lt one_lt_two h1
      _ = η := Real.rpow_logb two_pos (by norm_num) hη
  have e₁ : ((M.addHuman menu goals' target' cond' joint').sit πr πh').ppv
      (smWLogSumPP I κ ξ) (RoundState.round s) = -κ * Real.logb 2 (S + t) := by
    rw [sit_ppv_smWLogSumPP, Fin.sum_univ_castSucc]
    simp only [hold M πr πh hA menu goals' target' cond' joint' πh' hA' hK]
    rfl
  rw [e₀, e₁]
  have := hlog (x := S + t) (by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos ht0]
    exact ht)
  rwa [Real.dist_eq] at this

/-- **(P4a) for the weighted log-sum aggregate of the power of `fitC (levelCEndGAC 1)`**,
`ξ > 0` (`ipv_old_fitC`).

* `lam`: the factor `λ` (implicit)
* `κ`, `ξ`: the factors of the form (implicit)
* `hξ`: `0 < ξ`

The result is `AxiomP4aSM (smLdSumIP (fitC (levelCEndGAC 1)) λ)
(smWLogSumPP (smLdSumIP (fitC (levelCEndGAC 1)) λ) κ ξ)`. -/
theorem smWLogSumPP_fitC_axiomP4aSM {lam κ ξ : ℝ} (hξ : 0 < ξ) :
    AxiomP4aSM (smLdSumIP (fitC (levelCEndGAC 1)) lam)
      (smWLogSumPP (smLdSumIP (fitC (levelCEndGAC 1)) lam) κ ξ) :=
  axiomP4aSM_smWLogSumPP_of_old hξ fun M πr πh hA menu goals' target' cond' joint' πh' hA' hK h
    s => ipv_old_fitC M πr πh hA menu goals' target' cond' joint' πh' hA' hK h s

/-! ### The hypotheses are met together -/

/-- **The fitted objects meet the hypotheses of the sum form with (C01)**: the capability
`fitC (levelCEndGAC 1)`, its power `smLdSumIP … 1` and the aggregate `smWLogSumPP … 1 1`.

It has no parameters; the result is that the three objects meet the level C, (C01), (I1a) to
(I4b), (I7-S), (P1a), (P2a), (P8-S), (P3a), (P4a) and (P5-SC). -/
theorem axiomsPSumC01_fitC :
    AxiomC1cSM (fitC (levelCEndGAC 1)) ∧ AxiomC2aSM (fitC (levelCEndGAC 1)) ∧
    AxiomC3tSM (fitC (levelCEndGAC 1)) ∧ AxiomC4tSMEnd (fitC (levelCEndGAC 1)) ∧
    AxiomC5aSMEnd (fitC (levelCEndGAC 1)) ∧ AxiomC01SM (fitC (levelCEndGAC 1)) ∧
    AxiomI1aSM (fitC (levelCEndGAC 1)) (smLdSumIP (fitC (levelCEndGAC 1)) 1) ∧
    AxiomI2aSM (fitC (levelCEndGAC 1)) (smLdSumIP (fitC (levelCEndGAC 1)) 1) ∧
    AxiomI3aSM (fitC (levelCEndGAC 1)) (smLdSumIP (fitC (levelCEndGAC 1)) 1) ∧
    AxiomI4bSM (fitC (levelCEndGAC 1)) (smLdSumIP (fitC (levelCEndGAC 1)) 1) ∧
    AxiomI7SSM (smLdSumIP (fitC (levelCEndGAC 1)) 1) ∧
    AxiomP1aSM (smLdSumIP (fitC (levelCEndGAC 1)) 1)
      (smWLogSumPP (smLdSumIP (fitC (levelCEndGAC 1)) 1) 1 1) ∧
    AxiomP2aSM (smLdSumIP (fitC (levelCEndGAC 1)) 1)
      (smWLogSumPP (smLdSumIP (fitC (levelCEndGAC 1)) 1) 1 1) ∧
    AxiomP8SSM (smWLogSumPP (smLdSumIP (fitC (levelCEndGAC 1)) 1) 1 1) ∧
    AxiomP3aSM (smLdSumIP (fitC (levelCEndGAC 1)) 1)
      (smWLogSumPP (smLdSumIP (fitC (levelCEndGAC 1)) 1) 1 1) ∧
    AxiomP4aSM (smLdSumIP (fitC (levelCEndGAC 1)) 1)
      (smWLogSumPP (smLdSumIP (fitC (levelCEndGAC 1)) 1) 1 1) ∧
    AxiomP5SCSM (smWLogSumPP (smLdSumIP (fitC (levelCEndGAC 1)) 1) 1 1) := by
  have h1 := levelCEndGAC_axiomC1cSM 1
  have h2 := levelCEndGAC_axiomC2aSM (ω := 1) zero_le_one
  have h3 := levelCEndGAC_axiomC3tSM (ω := 1) one_pos
  have h4 := levelCEndGAC_axiomC4tSMEnd (ω := 1) zero_le_one
  have h5 := levelCEndGAC_axiomC5aSMEnd (ω := 1) zero_le_one
  have h01 := axiomC01SM_fitC h1 h2 h3 h4 h5
  have hS := shape_logSumI (axiomC2aSM_fitC h2) h01
  have hm : StrictMonoOn (id : ℝ → ℝ) (Set.Icc 0 1) := fun _ _ _ _ h => h
  have e := SMPMeanC01.smIPAt_smLdSumIP_one (fitC (levelCEndGAC 1))
  have i1 : AxiomI1aSM (fitC (levelCEndGAC 1)) (smLdSumIP (fitC (levelCEndGAC 1)) 1) := by
    rw [AxiomI1aSM, e]
    exact axiomI1aSM_of_shape hS
  have i2 : AxiomI2aSM (fitC (levelCEndGAC 1)) (smLdSumIP (fitC (levelCEndGAC 1)) 1) := by
    rw [AxiomI2aSM, e]
    exact axiomI2aSM_of_shape hS one_pos hm continuousOn_id rfl rfl
  have i3 : AxiomI3aSM (fitC (levelCEndGAC 1)) (smLdSumIP (fitC (levelCEndGAC 1)) 1) := by
    rw [AxiomI3aSM, e]
    exact axiomI3aSM_of_shape hS one_pos hm rfl
  have i4 : AxiomI4bSM (fitC (levelCEndGAC 1)) (smLdSumIP (fitC (levelCEndGAC 1)) 1) := by
    rw [AxiomI4bSM, e]
    exact axiomI4bSM_of_shape hS rfl
  have i7 : AxiomI7SSM (smLdSumIP (fitC (levelCEndGAC 1)) 1) :=
    axiomI7SSM_fitC (smLdSumIP_axiomI7S zero_le_one)
  obtain ⟨p1, p2, p3, -⟩ := smWLogSumPP_axiomsP
    (I := smLdSumIP (fitC (levelCEndGAC 1)) 1) (κ := 1) (ξ := 1) one_pos one_pos
  exact ⟨axiomC1cSM_fitC h1, axiomC2aSM_fitC h2, axiomC3tSM_fitC h3, axiomC4tSMEnd_fitC h4,
    axiomC5aSMEnd_fitC h5, h01, i1, i2, i3, i4, i7, p1, p2, smWLogSumPP_axiomP8S i7, p3,
    smWLogSumPP_fitC_axiomP4aSM one_pos, axiomP5SCSM_fitC (smWLogSumPP_axiomP5SC zero_le_one)⟩

/-- **The hypotheses of the sum form with (C01) are met together** (`axiomsPSumC01_fitC`).

It has no parameters; the result is the existence of `C`, `I` and `P` that meet the level C,
(C01), (I1a) to (I4b), (I7-S), (P1a), (P2a), (P8-S), (P3a), (P4a) and (P5-SC). -/
theorem exists_axiomsPSumC01 : ∃ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ),
    AxiomC1cSM C ∧ AxiomC2aSM C ∧ AxiomC3tSM C ∧ AxiomC4tSMEnd C ∧ AxiomC5aSMEnd C ∧
    AxiomC01SM C ∧
    AxiomI1aSM C I ∧ AxiomI2aSM C I ∧ AxiomI3aSM C I ∧ AxiomI4bSM C I ∧ AxiomI7SSM I ∧
    AxiomP1aSM I P ∧ AxiomP2aSM I P ∧ AxiomP8SSM P ∧ AxiomP3aSM I P ∧ AxiomP4aSM I P ∧
    AxiomP5SCSM P :=
  ⟨_, _, _, axiomsPSumC01_fitC⟩

/-- **The hypotheses of the weighted sum form with the scaling and (C01) are met together**: by
the objects of `axiomsPSumC01_fitC`, with the weighted readings of `smWLogSumPP_axiomsW` and
`smWLogSumPP_axiomPWScale`.

It has no parameters; the result is the existence of `C`, `I` and `P` that meet the level C,
(C01), (I1a) to (I4b), (I7-S), (P1a), (P2a), (P8-S), (P3a), (P4a), (P5-SC), (P1a) for weighted
players, (Split), the continuity in a weight and the scaling of the weights. -/
theorem exists_axiomsPWScaleC01 : ∃ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ),
    AxiomC1cSM C ∧ AxiomC2aSM C ∧ AxiomC3tSM C ∧ AxiomC4tSMEnd C ∧ AxiomC5aSMEnd C ∧
    AxiomC01SM C ∧
    AxiomI1aSM C I ∧ AxiomI2aSM C I ∧ AxiomI3aSM C I ∧ AxiomI4bSM C I ∧ AxiomI7SSM I ∧
    AxiomP1aSM I P ∧ AxiomP2aSM I P ∧ AxiomP8SSM P ∧ AxiomP3aSM I P ∧ AxiomP4aSM I P ∧
    AxiomP5SCSM P ∧ Weighted.AxiomP1a (SMWPPAt I P) ∧ Weighted.AxiomSplit (SMWPPAt I P) ∧
    AxiomPWContSM I P ∧ AxiomPWScaleSM I P := by
  obtain ⟨c1, c2, c3, c4, c5, c01, i1, i2, i3, i4, i7, p1, p2, p8, p3, p4, p5⟩ :=
    axiomsPSumC01_fitC
  obtain ⟨w1, ws, wc, -⟩ := smWLogSumPP_axiomsW
    (I := smLdSumIP (fitC (levelCEndGAC 1)) 1) (κ := 1) (ξ := 1) one_pos one_pos
  exact ⟨_, _, _, c1, c2, c3, c4, c5, c01, i1, i2, i3, i4, i7, p1, p2, p8, p3, p4, p5, w1, ws,
    wc, smWLogSumPP_axiomPWScale⟩

end SMPSumC01

end SafeAgents

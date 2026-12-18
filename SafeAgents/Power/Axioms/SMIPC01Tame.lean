import SafeAgents.Power.Axioms.SMIPC01

/-!
# Objects that meet the hypotheses of the level I with (C01)

The hypotheses of `SMFirstTheoremIPSepC01` are met, so that claim does not hold emptily
(`SMIPC01.exists_axiomsSepC01`).  The object `SMIPC01.tameC (levelCEndGAC 1)` is `levelCEndGAC 1`
where the time is in the state (`SMLeak.Timeable`, as the leak `SMLeak.leakC`) and the
probability of the goal, capped at 1, elsewhere (`SMIPC01.tame`); it meets the level C and (C01).
For every object `C` with (C2a) and (C01), `SMLeak.logSumI C` meets (I1a) to (I4b): every
realised profile has the shape `SMLeak.Shape 1 id` (`SMIPC01.shape_logSumI`).
-/

namespace SafeAgents

namespace SMIPC01

open SMLeak

section Tame

variable {S : GameSig} {Γ A X : Type} (W : WorldModel S X ℝ)
  (H : HumanModel S (GoalSet Γ A X ℝ) A X ℝ) (π : Profile S ℝ) (h : S.M) (g : Γ) (x : X)

/-- **the capability where no time is in the state**: the probability of the goal, capped at 1,
where it is positive, and 0 elsewhere.

* `S`, `Γ`, `A`, `X`: the signature, the goal labels, the aims and the states (implicit)
* `W`: the world model over ℝ
* `H`: the record
* `π`: the robot's profile
* `h`: the human
* `g`: the goal
* `x`: the state

The result is a real number. -/
noncomputable def tame : ℝ :=
  if 0 < prob W H π h g x then min (prob W H π h g x) 1 else 0

/-- `tame` is 0 exactly where the probability is not positive.

* `S`, `Γ`, `A`, `X`: the signature, the goal labels, the aims and the states (implicit)
* `W`: the world model
* `H`: the record
* `π`: the robot's profile
* `h`: the human
* `g`: the goal
* `x`: the state

The result is `tame W H π h g x = 0 ↔ ¬ 0 < prob W H π h g x`. -/
theorem tame_eq_zero_iff : tame W H π h g x = 0 ↔ ¬ 0 < prob W H π h g x := by
  unfold tame
  split_ifs with h1
  · exact ⟨fun h => absurd h (lt_min h1 one_pos).ne', fun h => absurd h1 h⟩
  · exact ⟨fun _ => h1, fun _ => rfl⟩

/-- `tame` lies in `[0, 1]`.

* `S`, `Γ`, `A`, `X`: the signature, the goal labels, the aims and the states (implicit)
* `W`: the world model
* `H`: the record
* `π`: the robot's profile
* `h`: the human
* `g`: the goal
* `x`: the state

The result is `tame W H π h g x ∈ [0, 1]`. -/
theorem tame_mem : tame W H π h g x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold tame
  split_ifs with h1
  · exact ⟨(lt_min h1 one_pos).le, min_le_right _ _⟩
  · exact ⟨le_rfl, zero_le_one⟩

end Tame

open Classical in
/-- **the tame capability object**: `C₀` where the time is in the state (`Timeable`), `tame`
elsewhere.

* `C₀`: the capability object on the timed part

The result is an object of the capability over ℝ. -/
noncomputable def tameC (C₀ : GACObject ℝ) : GACObject ℝ where
  rule := C₀.rule
  val := fun {_ _ _ _} W H π h g x =>
    if Timeable W then C₀.val W H π h g x else tame W H π h g x

/-- Where the time is in the state, `tameC C₀` has the capabilities of `C₀`.

* `C₀`: the capability object on the timed part
* `σ`: the situation
* `hT`: the time is in the state of `σ`
* `h`: the human
* `g`: the goal
* `x`: the state

The result is `σ.capv (tameC C₀) h g x = σ.capv C₀ h g x`. -/
theorem capv_tameC (C₀ : GACObject ℝ) (σ : SemiMarkovSit ℝ) (hT : Timeable σ.W) (h : σ.S.M)
    (g : σ.Γ) (x : σ.X) : σ.capv (tameC C₀) h g x = σ.capv C₀ h g x :=
  ite_eq_left hT

/-- Where no time is in the state, `tameC C₀` has the capabilities `tame`.

* `C₀`: the capability object on the timed part
* `σ`: the situation
* `hT`: no time is in the state of `σ`
* `h`: the human
* `g`: the goal
* `x`: the state

The result is `σ.capv (tameC C₀) h g x = tame σ.W σ.H σ.π h g x`. -/
theorem capv_tameC_of_not (C₀ : GACObject ℝ) (σ : SemiMarkovSit ℝ) (hT : ¬ Timeable σ.W)
    (h : σ.S.M) (g : σ.Γ) (x : σ.X) : σ.capv (tameC C₀) h g x = tame σ.W σ.H σ.π h g x :=
  ite_eq_right hT

/-- **(C1c) passes to `tameC`**.

* `C₀`: the capability object on the timed part (implicit)
* `h1`: `C₀` meets (C1c) on the timed part

The result is `AxiomC1cSM (tameC C₀)`. -/
theorem axiomC1cSM_tameC {C₀ : GACObject ℝ} (h1 : AxiomC1cSM C₀) : AxiomC1cSM (tameC C₀) := by
  intro σ₁ h₁ g₁ x₁ σ₂ h₂ g₂ x₂ hA₁ hA₂ hg₁ hg₂ hs₁ hs₂ hL
  rw [capv_tameC C₀ _ ⟨_, _, hA₁.2⟩, capv_tameC C₀ _ ⟨_, _, hA₂.2⟩]
  exact h1 σ₁ h₁ g₁ x₁ σ₂ h₂ g₂ x₂ hA₁ hA₂ hg₁ hg₂ hs₁ hs₂ hL

/-- **(C2a) passes to `tameC`**: where no time is in the state, `tame` is 0 exactly where the
probability is not positive.

* `C₀`: the capability object on the timed part (implicit)
* `h2`: `C₀` meets (C2a)

The result is `AxiomC2aSM (tameC C₀)`. -/
theorem axiomC2aSM_tameC {C₀ : GACObject ℝ} (h2 : AxiomC2aSM C₀) : AxiomC2aSM (tameC C₀) := by
  intro σ h g x hA hg hx
  by_cases hT : Timeable σ.W
  · rw [capv_tameC C₀ σ hT]
    exact h2 σ h g x hA hg hx
  · rw [capv_tameC_of_not C₀ σ hT]
    exact tame_eq_zero_iff _ _ _ _ _ _

/-- **(C3-t) passes to `tameC`**.

* `C₀`: the capability object on the timed part (implicit)
* `h3`: `C₀` meets (C3-t) on the timed part

The result is `AxiomC3tSM (tameC C₀)`. -/
theorem axiomC3tSM_tameC {C₀ : GACObject ℝ} (h3 : AxiomC3tSM C₀) : AxiomC3tSM (tameC C₀) := by
  intro σ h g x hA hg hx
  rw [capv_tameC C₀ _ ⟨_, _, hA.2⟩]
  exact h3 σ h g x hA hg hx

/-- **The steps read at the end of the event are those of `C₀`**.

* `C₀`: the capability object on the timed part
* `d`: the duration
* `ℓ`: the law of the next capability
* `c`: the capability

The result is `SMGACStepEnd (tameC C₀) d ℓ c ↔ SMGACStepEnd C₀ d ℓ c`. -/
theorem smGACStepEnd_tameC (C₀ : GACObject ℝ) (d : ℝ) (ℓ : Meas ℝ ℝ) (c : ℝ) :
    SMGACStepEnd (tameC C₀) d ℓ c ↔ SMGACStepEnd C₀ d ℓ c := by
  constructor
  · rintro ⟨σ, h, g, x, hA, hg, hs, hTg, hnt, hd, hℓ, hc⟩
    have e : σ.capv (tameC C₀) h g = σ.capv C₀ h g := funext (capv_tameC C₀ _ ⟨_, _, hA.2⟩ h g)
    rw [e] at hℓ hc
    exact ⟨σ, h, g, x, hA, hg, hs, hTg, hnt, hd, hℓ, hc⟩
  · rintro ⟨σ, h, g, x, hA, hg, hs, hTg, hnt, hd, hℓ, hc⟩
    have e : σ.capv (tameC C₀) h g = σ.capv C₀ h g := funext (capv_tameC C₀ _ ⟨_, _, hA.2⟩ h g)
    refine ⟨σ, h, g, x, hA, hg, hs, hTg, hnt, hd, ?_, ?_⟩
    · rw [e]
      exact hℓ
    · rw [e]
      exact hc

/-- **(C4-t) read at the end of the event passes to `tameC`**.

* `C₀`: the capability object on the timed part (implicit)
* `h4`: `C₀` meets it

The result is `AxiomC4tSMEnd (tameC C₀)`. -/
theorem axiomC4tSMEnd_tameC {C₀ : GACObject ℝ} (h4 : AxiomC4tSMEnd C₀) :
    AxiomC4tSMEnd (tameC C₀) := by
  simpa only [AxiomC4tSMEnd, smGACStepEnd_tameC] using h4

/-- **(C5a) read at the end of the event passes to `tameC`**.

* `C₀`: the capability object on the timed part (implicit)
* `h5`: `C₀` meets it

The result is `AxiomC5aSMEnd (tameC C₀)`. -/
theorem axiomC5aSMEnd_tameC {C₀ : GACObject ℝ} (h5 : AxiomC5aSMEnd C₀) :
    AxiomC5aSMEnd (tameC C₀) := by
  simpa only [AxiomC5aSMEnd, smGACStepEnd_tameC] using h5

/-- **`tameC C₀` meets (C01)** if `C₀` meets the level C: where the time is in the state the
situation is a timed one (`capv_mem_Icc_of_axioms`), elsewhere `tame` lies in `[0, 1]`.

* `C₀`: the capability object on the timed part (implicit)
* `h1`, `h2`, `h3`, `h4`, `h5`: `C₀` meets (C1c), (C2a), (C3-t), (C4-t) and (C5a), read at the
  end of the event

The result is `AxiomC01SM (tameC C₀)`. -/
theorem axiomC01SM_tameC {C₀ : GACObject ℝ} (h1 : AxiomC1cSM C₀) (h2 : AxiomC2aSM C₀)
    (h3 : AxiomC3tSM C₀) (h4 : AxiomC4tSMEnd C₀) (h5 : AxiomC5aSMEnd C₀) :
    AxiomC01SM (tameC C₀) := by
  intro σ h g x hA hg hx
  by_cases hT : Timeable σ.W
  · rw [capv_tameC C₀ σ hT]
    obtain ⟨t, τ, hTim⟩ := hT
    exact capv_mem_Icc_of_axioms h1 h2 h3 h4 h5
      ({ toSemiMarkovSit := σ, t := t, τ := τ } : TimedSit ℝ) h g x ⟨hA, hTim⟩ hg hx
  · rw [capv_tameC_of_not C₀ σ hT]
    exact tame_mem _ _ _ _ _ _

/-- **The level C with (C01) is met**: by `tameC (levelCEndGAC 1)`.

It has no parameters; the result is the existence of a capability object over ℝ that meets
(C1c), (C2a), (C3-t), (C4-t) and (C5a), read at the end of the event, and (C01). -/
theorem exists_axiomsC01 : ∃ C : GACObject ℝ, AxiomC1cSM C ∧ AxiomC2aSM C ∧ AxiomC3tSM C ∧
    AxiomC4tSMEnd C ∧ AxiomC5aSMEnd C ∧ AxiomC01SM C := by
  have h1 := levelCEndGAC_axiomC1cSM 1
  have h2 := levelCEndGAC_axiomC2aSM (ω := 1) zero_le_one
  have h3 := levelCEndGAC_axiomC3tSM (ω := 1) one_pos
  have h4 := levelCEndGAC_axiomC4tSMEnd (ω := 1) zero_le_one
  have h5 := levelCEndGAC_axiomC5aSMEnd (ω := 1) zero_le_one
  exact ⟨tameC (levelCEndGAC 1), axiomC1cSM_tameC h1, axiomC2aSM_tameC h2, axiomC3tSM_tameC h3,
    axiomC4tSMEnd_tameC h4, axiomC5aSMEnd_tameC h5, axiomC01SM_tameC h1 h2 h3 h4 h5⟩

/-- **With (C2a) and (C01), every realised profile of `logSumI C` has the shape `Shape 1 id`**:
entries in `[0, 1]`, a positive entry (`fill_of_smIPAt`), and the power `ld Σ`.

* `C`: the capability object (implicit)
* `h2`: (C2a)
* `h01`: (C01)
* `m`: the profile
* `v`: the power
* `hR`: `(m, v)` is realised for `logSumI C`

The result is `Shape 1 id m v`. -/
theorem shape_logSumI {C : GACObject ℝ} (h2 : AxiomC2aSM C) (h01 : AxiomC01SM C)
    (m : Multiset ℝ) (v : ℝ) (hR : SMIPAt C (logSumI C) m v) : Shape 1 id m v := by
  have hfill := fill_of_smIPAt h2 h01 hR
  have h5 : (5 : ℝ) ∉ m := fun h5 => absurd (hfill.1 5 h5).2 (by norm_num)
  refine ⟨fun y hy => Or.inl (hfill.1 y hy), hfill.2, fun h => absurd h h5, ?_⟩
  rw [inner_eq_sum h5, Multiset.map_id, one_mul]
  obtain ⟨σ, h, x, goals, tg, vol, hA, hh, hL, hnd, hx, rfl, rfl⟩ := hR
  show Real.logb 2 ((goalList (σ.H.goals h)).map fun g => C.val σ.W σ.H σ.π h g x).sum
    = Real.logb 2 (((goals.map fun g => σ.capv C h g x : List ℝ) : Multiset ℝ)).sum
  rw [hL, ← Multiset.sum_coe, goalList_map hnd]
  rfl

/-- **The hypotheses of `SMFirstTheoremIPSepC01` are met**: by `tameC (levelCEndGAC 1)` and
`logSumI` of it (`shape_logSumI` and the lemmas `SMLeak.axiomI1aSM_of_shape` to
`SMLeak.axiomI4bSM_of_shape`).

It has no parameters; the result is the existence of a capability object `C` and an individual
power object `I` over ℝ that meet (C1c), (C2a), (C3-t), (C4-t), (C5a), (C01), (I1a), (I2a), (I3a)
and (I4b). -/
theorem exists_axiomsSepC01 : ∃ (C : GACObject ℝ) (I : IPObject ℝ), AxiomC1cSM C ∧
    AxiomC2aSM C ∧ AxiomC3tSM C ∧ AxiomC4tSMEnd C ∧ AxiomC5aSMEnd C ∧ AxiomC01SM C ∧
    AxiomI1aSM C I ∧ AxiomI2aSM C I ∧ AxiomI3aSM C I ∧ AxiomI4bSM C I := by
  obtain ⟨C, h1, h2, h3, h4, h5, h01⟩ := exists_axiomsC01
  have hS := shape_logSumI h2 h01
  have hm : StrictMonoOn (id : ℝ → ℝ) (Set.Icc 0 1) := fun _ _ _ _ h => h
  exact ⟨C, logSumI C, h1, h2, h3, h4, h5, h01, axiomI1aSM_of_shape hS,
    axiomI2aSM_of_shape hS one_pos hm continuousOn_id rfl rfl,
    axiomI3aSM_of_shape hS one_pos hm rfl, axiomI4bSM_of_shape hS rfl⟩

end SMIPC01

end SafeAgents

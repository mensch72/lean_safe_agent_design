import SafeAgents.Power.Axioms.TickZ2
import SafeAgents.Power.Axioms.LevelCDead

/-!
# (I7-Z) against (I5a) and against formula (2) on the timed part of the SemiMarkov domain

A situation of the Tick domain is a timed situation of the SemiMarkov domain (`levelCTimedOf`,
`SafeAgents/Power/Axioms/LevelCDead.lean`), and the race product of two such situations is that of
the timed situations.  So the axioms of the SemiMarkov domain give those of the Tick domain
(`axiomI7Z_of_SM`, `axiomI5aTick_of_SM`, `tickGACPowForm_of_SM`), and the contradictions of
`SafeAgents/Power/Axioms/TickZ2.lean` hold there too (wave 12, task S3TC):

* `not_axiomI7ZSM_of_axiomI5aSM`: (I7-Z) (`AxiomI7ZSM`) contradicts (I5a);
* `not_axiomI7ZSM_of_logPowSM`: it contradicts formula (2).
-/

namespace SafeAgents

/-! ### From the SemiMarkov domain to the Tick domain -/

/-- **A profile of capabilities realised on the Tick domain is realised on the SemiMarkov domain**,
with the same power, by the same situation read as a timed one.

* `C`, `I`: the capability object and the individual power (implicit)
* `m`, `v`: the list of capabilities and the value of the power (implicit)
* `h`: they are realised on the Tick domain

The result is that they are realised on the SemiMarkov domain. -/
theorem smIPAt_of_tick {C : GACObject ℝ} {I : IPObject ℝ} {m : Multiset ℝ} {v : ℝ}
    (h : TickIPAt C I m v) : SMIPAt C I m v := by
  obtain ⟨σ, h, x, goals, tg, vol, hA, hh, hL, hn, hx, hm, hv⟩ := h
  exact ⟨(levelCTimedOf σ).toSemiMarkovSit, h, x, goals, tg, vol, (levelCTimedOf_adm hA).1, hh, hL,
    hn, hx, hm, hv⟩

/-- (I5a) on the SemiMarkov domain gives (I5a) on the Tick domain.

* `C`, `I`: the capability object and the individual power (implicit)
* `h`: (I5a) on the SemiMarkov domain

The result is (I5a) on the Tick domain. -/
theorem axiomI5aTick_of_SM {C : GACObject ℝ} {I : IPObject ℝ} (h : AxiomI5aSM C I) :
    AxiomI5aTick C I := fun r x y δ v₁ v₂ hxy hδ h₁ h₂ =>
  h r x y δ v₁ v₂ hxy hδ (smIPAt_of_tick h₁) (smIPAt_of_tick h₂)

/-- **An admissible race product of two situations of the Tick domain is an admissible race
product of the timed situations.**

* `σ₁`, `σ₂`: the two situations (implicit)
* `μ`, `κ`: the matching of the movers and its way back (implicit)
* `h`: the product is admissible on the Tick domain

The result is that it is admissible as a product of timed situations. -/
theorem levelCTimedOf_parAdm {σ₁ σ₂ : TickSit ℝ} {μ : σ₁.S.M → σ₂.S.M} {κ : σ₂.S.M → σ₁.S.M}
    (h : σ₁.ParAdm σ₂ μ κ) : (levelCTimedOf σ₁).ParAdm (levelCTimedOf σ₂) μ κ := by
  obtain ⟨hT, hπ, hw⟩ := h
  refine ⟨⟨hT.toSemiMarkov, hπ, hw⟩, ?_⟩
  have e₁ : ((levelCTimedOf σ₁).par (levelCTimedOf σ₂) μ κ).t =
      fun x => ((parTime σ₁.t σ₂.t x : ℤ) : ℝ) := funext fun x => parTime_cast σ₁.t σ₂.t x
  have e₂ : ((levelCTimedOf σ₁).par (levelCTimedOf σ₂) μ κ).τ =
      fun x => ((parEventTime σ₁.t σ₁.τ σ₂.t σ₂.τ x : ℤ) : ℝ) :=
    funext fun x => parEventTime_cast σ₁.t σ₁.τ σ₂.t σ₂.τ x
  rw [e₁, e₂]
  exact ⟨hT.time, hT.events⟩

/-- **(I7-Z) on the SemiMarkov domain gives (I7-Z) on the Tick domain.**

* `I`: the individual power (implicit)
* `h`: (I7-Z) on the timed part of the SemiMarkov domain

The result is (I7-Z) on the Tick domain. -/
theorem axiomI7Z_of_SM {I : IPObject ℝ} (h : AxiomI7ZSM I) : AxiomI7Z I := by
  intro σ₁ σ₂ μ κ j x₁ r hA₁ hA₂ hP hj hD
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hD
  refine h (levelCTimedOf σ₁) (levelCTimedOf σ₂) μ κ j x₁ r 1 (levelCTimedOf_adm hA₁)
    (levelCTimedOf_adm hA₂) (levelCTimedOf_parAdm hP) hj
    ⟨one_pos, h1, h2, congrArg (Int.cast : ℤ → ℝ) h3, fun p hp => ?_, fun p hp => ?_, h6, h7⟩
  · have := h4 p hp
    show ((σ₁.τ p.2 : ℤ) : ℝ) - ((σ₁.t x₁ : ℤ) : ℝ) = 1
    exact_mod_cast this
  · have := h5 p hp
    show ((σ₂.τ p.2 : ℤ) : ℝ) - ((σ₂.t r : ℤ) : ℝ) = 0
    exact_mod_cast this

/-- **The power form of the level C on the timed part gives that on the Tick domain**: the law of
the hitting time of the timed reading is the cast of the integer one, and the hitting times are not
negative.

* `C`: the capability object (implicit)
* `h`: `C` has the form `SMGACPowForm`

The result is that `C` has the form `TickGACPowForm`. -/
theorem tickGACPowForm_of_SM {C : GACObject ℝ} (h : SMGACPowForm C) : TickGACPowForm C := by
  obtain ⟨s, a, hs, ha, ha1, h⟩ := h
  refine ⟨s, a, hs, ha, ha1, fun σ j g x hA hg hx => ?_⟩
  refine (h (levelCTimedOf σ) j g x (levelCTimedOf_adm hA) hg hx).trans ?_
  congr 1
  rw [← FinDist.expect_toFinsupp, levelCTimedOf_hitTimeLaw, Meas.expect_map,
    FinDist.expect_toFinsupp]
  refine FinDist.expect_congr _ _ _ fun o ho hw => ?_
  rcases o with ⟨_ | k, u⟩
  · rfl
  · have hk := LevelCEndPow.tick_hitTime_nonneg hA hg x k ⟨u, ho, hw⟩
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    show Real.rpow a (((m : ℕ) : ℤ) : ℝ) = a ^ m
    rw [Int.cast_natCast]
    exact Real.rpow_natCast a m

/-! ### The contradictions -/

/-- **(I7-Z) contradicts (I5a) on the timed part of the SemiMarkov domain**: no individual power
that is a function of the list of capabilities meets both, for a capability of the power form
(`not_axiomI7Z_of_axiomI5aTick`, by `axiomI7Z_of_SM`).

* `C`: the capability object (implicit)
* `I`: the individual power (implicit)
* `hC`: `C` has the form `SMGACPowForm`
* `hfun`: the power is a function of the list of capabilities
* `h5`: (I5a) on the SemiMarkov domain

The result is that `I` does not meet (I7-Z). -/
theorem not_axiomI7ZSM_of_axiomI5aSM {C : GACObject ℝ} {I : IPObject ℝ} (hC : SMGACPowForm C)
    (hfun : ∀ m v v', SMIPAt C I m v → SMIPAt C I m v' → v = v') (h5 : AxiomI5aSM C I) :
    ¬ AxiomI7ZSM I := fun h7 =>
  not_axiomI7Z_of_axiomI5aTick (Z2Gadget.meanForm_of_powForm (tickGACPowForm_of_SM hC))
    (fun m v v' h h' => hfun m v v' (smIPAt_of_tick h) (smIPAt_of_tick h'))
    (axiomI5aTick_of_SM h5) (axiomI7Z_of_SM h7)

/-- **(I7-Z) contradicts formula (2) on the timed part of the SemiMarkov domain**: the individual
power `λ ld ∑ C^ζ` with `λ > 0` and `ζ > 0` does not meet (I7-Z), for a capability of the power
form (`not_axiomI7Z_of_logPowTick`, by `axiomI7Z_of_SM`).

* `C`: the capability object (implicit)
* `I`: the individual power (implicit)
* `hC`: `C` has the form `SMGACPowForm`
* `lam`, `ζ`: the parameters of formula (2) (implicit)
* `hlam`: `0 < lam`
* `hζ`: `0 < ζ`
* `hI`: the individual power is `lam * ld ∑ C^ζ` at every realised list of capabilities

The result is that `I` does not meet (I7-Z). -/
theorem not_axiomI7ZSM_of_logPowSM {C : GACObject ℝ} {I : IPObject ℝ} (hC : SMGACPowForm C)
    {lam ζ : ℝ} (hlam : 0 < lam) (hζ : 0 < ζ) (hI : ∀ (m : Multiset ℝ) (v : ℝ), SMIPAt C I m v →
      v = lam * Real.logb 2 (m.map fun a => a ^ ζ).sum) : ¬ AxiomI7ZSM I := fun h7 =>
  not_axiomI7Z_of_logPowTick (Z2Gadget.meanForm_of_powForm (tickGACPowForm_of_SM hC)) hlam hζ
    (fun m v h => hI m v (smIPAt_of_tick h)) (axiomI7Z_of_SM h7)

end SafeAgents

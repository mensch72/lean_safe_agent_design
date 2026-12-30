import Trial.Power.OwnReference.CandidatePolicyHomotopy
import Trial.Power.OwnReference.ParContinuity
import Trial.Power.Axioms.TwoRatesChoice

/-!
# Strength homotopies of the finite-horizon soft candidate rule

For a fixed choice point, scale the assistance and long-term-power strengths by
a common factor `t`.  The soft-maximum reference and the shortfall penalty do
not change.  Consequently the net score is affine in `t`: a scaled slope plus a
fixed residual.  This gives a continuous policy graph, an explicit zero-strength
endpoint, and an infinite-strength limit on the maximisers of the slope, with
the residual score breaking ties.
-/

namespace SafeAgents.TwoRates.RoundSoftStrengthHomotopy

open Filter Set Topology
open SafeAgents.Constrained
open SafeAgents.CandidatePolicyHomotopy
open SafeAgents.Constrained.ParHomotopy

variable {A : Type}

/-- Scale the two varying strengths of a rule by a common factor. -/
noncomputable def roundSoftScalePar (P : Par) (t : ℝ) : Par :=
  P.withStrengths (t * P.betaA) (t * P.betaP)

/-- The soft-maximum reference used by `roundSoftPolicy`.  It is unchanged by
`roundSoftScalePar`, since that operation leaves `beta` unchanged. -/
noncomputable def roundSoftReference (P : Par) (c : ChoicePoint A) : ℝ :=
  softMax P.beta c.menu c.after

/-- The coefficient of the common strength scale in an action's net score. -/
noncomputable def roundSoftSlope (P : Par) (c : ChoicePoint A) (a : A) : ℝ :=
  P.weight (roundSoftReference P c) * P.betaA * c.assist a +
    (1 - P.weight (roundSoftReference P c)) * P.betaP * c.after a

/-- The unscaled shortfall-penalty part of an action's net score. -/
noncomputable def roundSoftResidual (P : Par) (c : ChoicePoint A) (a : A) : ℝ :=
  -P.penalty (roundSoftReference P c) * max 0 (roundSoftReference P c - c.after a)

/-- The finite-horizon soft candidate policy on the common strength ray. -/
noncomputable def roundSoftStrengthPolicy (P : Par) (c : ChoicePoint A) (t : ℝ) :
    A → ℝ :=
  roundSoftPolicy (roundSoftScalePar P t) c

/-- The graph of the finite-horizon soft candidate policy over a set of scales. -/
noncomputable def roundSoftStrengthGraph (P : Par) (c : ChoicePoint A) (s : Set ℝ) :
    Set (ℝ × (A → ℝ)) :=
  strengthGraph (roundSoftStrengthPolicy P c) s

/-- After scaling both strengths, the net score is affine in the scale. -/
theorem roundSoftScalePar_net (P : Par) (c : ChoicePoint A) (t : ℝ) (a : A) :
    (roundSoftScalePar P t).net c (roundSoftReference P c) a =
      t * roundSoftSlope P c a + roundSoftResidual P c a := by
  simp only [Par.net_eq, roundSoftScalePar, Par.withStrengths, roundSoftSlope,
    roundSoftResidual, Par.weight, Par.penalty]
  ring

/-- The scaled finite-horizon policy is the Boltzmann law of its affine scores. -/
theorem roundSoftStrengthPolicy_eq_boltz (P : Par) (hβ : 0 < P.beta)
    (c : ChoicePoint A) (t : ℝ) :
    roundSoftStrengthPolicy P c t =
      fun a => (boltz c.menu
        (fun b => t * roundSoftSlope P c b + roundSoftResidual P c b)).toFinsupp a := by
  have hβ' : 0 < (roundSoftScalePar P t).beta := by
    simpa [roundSoftScalePar, Par.withStrengths] using hβ
  funext a
  change (roundSoftScalePar P t).law c (roundSoftReference P c) a = _
  rw [congrFun (law_eq_boltz hβ' c (roundSoftReference P c)) a]
  apply congrArg (fun s : A → ℝ => (boltz c.menu s).toFinsupp a)
  funext b
  exact roundSoftScalePar_net P c t b

/-- The whole finite-horizon soft policy depends continuously on the common
strength scale.  Only positivity of the soft-max sharpness and penalty floor is
needed; the scaled strengths themselves may pass through zero. -/
theorem continuous_roundSoftStrengthPolicy {P : Par} (hβ : 0 < P.beta)
    (hfloor : 0 < P.floor) (c : ChoicePoint A)
    (hl : c.menu ≠ []) (hn : c.menu.Nodup) :
    Continuous (roundSoftStrengthPolicy P c) := by
  have h := continuous_law_betaA_betaP (P := P) hβ hfloor c hl hn
    (roundSoftReference P c)
  have hmap : Continuous (fun t : ℝ => (t * P.betaA, t * P.betaP)) :=
    (continuous_id.mul continuous_const).prodMk (continuous_id.mul continuous_const)
  have hc := h.comp hmap
  apply hc.congr
  intro t
  funext a
  rfl

/-- At zero common scale, assistance and long-term power disappear and the
policy is exactly the Boltzmann law of the residual shortfall penalties. -/
theorem roundSoftStrengthPolicy_zero (P : Par) (hβ : 0 < P.beta)
    (c : ChoicePoint A) :
    roundSoftStrengthPolicy P c 0 =
      fun a => (boltz c.menu (roundSoftResidual P c)).toFinsupp a := by
  simpa only [zero_mul, zero_add] using roundSoftStrengthPolicy_eq_boltz P hβ c 0

/-- The zero-strength endpoint is also the limit from the positive strength
ray. -/
theorem tendsto_roundSoftStrengthPolicy_zero {P : Par} (hβ : 0 < P.beta)
    (hfloor : 0 < P.floor) (c : ChoicePoint A)
    (hl : c.menu ≠ []) (hn : c.menu.Nodup) :
    Tendsto (roundSoftStrengthPolicy P c) (nhdsWithin 0 (Ioi 0))
      (𝓝 (roundSoftStrengthPolicy P c 0)) := by
  simpa using ((continuous_roundSoftStrengthPolicy hβ hfloor c hl hn).tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))

/-- As the common strength tends to infinity, the policy converges to the
Boltzmann law on the maximisers of the slope.  The fixed residual score breaks
ties between those maximisers. -/
theorem tendsto_roundSoftStrengthPolicy_atTop (P : Par) (hβ : 0 < P.beta)
    (c : ChoicePoint A) (hn : c.menu.Nodup) {a₀ : A} (ha₀ : a₀ ∈ c.menu)
    (hmax : ∀ b ∈ c.menu, roundSoftSlope P c b ≤ roundSoftSlope P c a₀) (a : A) :
    Tendsto (fun t => roundSoftStrengthPolicy P c t a) atTop
      (𝓝 ((boltz (c.menu.filter fun b => roundSoftSlope P c b = roundSoftSlope P c a₀)
        (roundSoftResidual P c)).toFinsupp a)) := by
  simpa only [roundSoftStrengthPolicy_eq_boltz P hβ] using
    (tendsto_boltz_affine_atTop (l := c.menu) hn (roundSoftSlope P c)
      (roundSoftResidual P c) ha₀ hmax a)

/-- If one action has strictly largest slope, its probability tends to one. -/
theorem tendsto_roundSoftStrengthPolicy_atTop_of_strict (P : Par) (hβ : 0 < P.beta)
    (c : ChoicePoint A) (hn : c.menu.Nodup) {a₀ : A} (ha₀ : a₀ ∈ c.menu)
    (hstrict : ∀ b ∈ c.menu, b ≠ a₀ → roundSoftSlope P c b < roundSoftSlope P c a₀) :
    Tendsto (fun t => roundSoftStrengthPolicy P c t a₀) atTop (𝓝 1) := by
  simpa only [roundSoftStrengthPolicy_eq_boltz P hβ] using
    (tendsto_boltz_affine_atTop_of_strict (l := c.menu) hn (roundSoftSlope P c)
      (roundSoftResidual P c) ha₀ hstrict)

/-- The strength graph over any connected set of scales is connected. -/
theorem isConnected_roundSoftStrengthGraph {P : Par} (hβ : 0 < P.beta)
    (hfloor : 0 < P.floor) (c : ChoicePoint A)
    (hl : c.menu ≠ []) (hn : c.menu.Nodup) {s : Set ℝ} (hs : IsConnected s) :
    IsConnected (roundSoftStrengthGraph P c s) := by
  simpa only [roundSoftStrengthGraph] using
    isConnected_strengthGraph hs (continuous_roundSoftStrengthPolicy hβ hfloor c hl hn)

/-- The nonnegative strength graph is path connected. -/
theorem isPathConnected_roundSoftStrengthGraph_Ici {P : Par} (hβ : 0 < P.beta)
    (hfloor : 0 < P.floor) (c : ChoicePoint A)
    (hl : c.menu ≠ []) (hn : c.menu.Nodup) :
    IsPathConnected (roundSoftStrengthGraph P c (Ici 0)) := by
  simpa only [roundSoftStrengthGraph] using
    isPathConnected_strengthGraph
      ((convex_Ici (0 : ℝ)).isPathConnected nonempty_Ici)
      (continuous_roundSoftStrengthPolicy hβ hfloor c hl hn)

/-- The component through the zero-strength policy is the whole nonnegative
strength graph. -/
theorem connectedComponentIn_roundSoftStrengthGraph_Ici {P : Par}
    (hβ : 0 < P.beta) (hfloor : 0 < P.floor) (c : ChoicePoint A)
    (hl : c.menu ≠ []) (hn : c.menu.Nodup) :
    connectedComponentIn (roundSoftStrengthGraph P c (Ici 0))
      (0, roundSoftStrengthPolicy P c 0) = roundSoftStrengthGraph P c (Ici 0) := by
  simpa only [roundSoftStrengthGraph] using
    (connectedComponentIn_strengthGraph
      (π := roundSoftStrengthPolicy P c) (s := Ici (0 : ℝ)) isPreconnected_Ici
      (continuous_roundSoftStrengthPolicy hβ hfloor c hl hn)
      (show (0 : ℝ) ∈ Ici 0 from mem_Ici.2 le_rfl))

/-- The component through the zero-strength policy contains a policy at every
nonnegative common scale, and its scale projection is exactly `Ici 0`. -/
theorem fst_connectedComponentIn_roundSoftStrengthGraph_Ici {P : Par}
    (hβ : 0 < P.beta) (hfloor : 0 < P.floor) (c : ChoicePoint A)
    (hl : c.menu ≠ []) (hn : c.menu.Nodup) :
    Prod.fst '' connectedComponentIn (roundSoftStrengthGraph P c (Ici 0))
      (0, roundSoftStrengthPolicy P c 0) = Ici 0 := by
  rw [connectedComponentIn_roundSoftStrengthGraph_Ici hβ hfloor c hl hn]
  simpa only [roundSoftStrengthGraph] using
    fst_strengthGraph (roundSoftStrengthPolicy P c) (Ici (0 : ℝ))

/-! ### The two-round, two-action choice -/

/-- The `hold` slope in the explicit two-round choice. -/
theorem roundSoftSlope_roundChoice_hold (P : Par) (a g θ R x qH qU : ℝ) :
    roundSoftSlope P (roundChoice a g θ R x qH qU) .hold =
      P.weight (roundSoftReference P (roundChoice a g θ R x qH qU)) * P.betaA * qH +
        (1 - P.weight (roundSoftReference P (roundChoice a g θ R x qH qU))) * P.betaP *
          roundL g θ 2 (roundTwoV a R 0) := by
  rfl

/-- The `use` slope in the explicit two-round choice. -/
theorem roundSoftSlope_roundChoice_use (P : Par) (a g θ R x qH qU : ℝ) :
    roundSoftSlope P (roundChoice a g θ R x qH qU) .use =
      P.weight (roundSoftReference P (roundChoice a g θ R x qH qU)) * P.betaA * qU +
        (1 - P.weight (roundSoftReference P (roundChoice a g θ R x qH qU))) * P.betaP *
          roundL g θ 2 (roundTwoV a R x) := by
  rfl

/-- The `hold` residual in the explicit two-round choice. -/
theorem roundSoftResidual_roundChoice_hold (P : Par) (a g θ R x qH qU : ℝ) :
    roundSoftResidual P (roundChoice a g θ R x qH qU) .hold =
      -P.penalty (roundSoftReference P (roundChoice a g θ R x qH qU)) *
        max 0 (roundSoftReference P (roundChoice a g θ R x qH qU) -
          roundL g θ 2 (roundTwoV a R 0)) := by
  rfl

/-- The `use` residual in the explicit two-round choice. -/
theorem roundSoftResidual_roundChoice_use (P : Par) (a g θ R x qH qU : ℝ) :
    roundSoftResidual P (roundChoice a g θ R x qH qU) .use =
      -P.penalty (roundSoftReference P (roundChoice a g θ R x qH qU)) *
        max 0 (roundSoftReference P (roundChoice a g θ R x qH qU) -
          roundL g θ 2 (roundTwoV a R x)) := by
  rfl

/-- Continuity of the common-strength path for the explicit `roundChoice`. -/
theorem continuous_roundChoiceStrengthPolicy {P : Par} (hβ : 0 < P.beta)
    (hfloor : 0 < P.floor) (a g θ R x qH qU : ℝ) :
    Continuous (fun t => roundSoftStrengthPolicy P
      (roundChoice a g θ R x qH qU) t) := by
  exact continuous_roundSoftStrengthPolicy hβ hfloor _
    (by simp [roundChoice]) (by simp [roundChoice])

/-- For `roundChoice`, the zero-scale component projects onto every
nonnegative common strength. -/
theorem fst_connectedComponentIn_roundChoiceStrengthGraph_Ici {P : Par}
    (hβ : 0 < P.beta) (hfloor : 0 < P.floor) (a g θ R x qH qU : ℝ) :
    Prod.fst '' connectedComponentIn
      (roundSoftStrengthGraph P (roundChoice a g θ R x qH qU) (Ici 0))
      (0, roundSoftStrengthPolicy P (roundChoice a g θ R x qH qU) 0) = Ici 0 := by
  exact fst_connectedComponentIn_roundSoftStrengthGraph_Ici hβ hfloor _
    (by simp [roundChoice]) (by simp [roundChoice])

/-- The zero-scale `use` probability in the two-round choice is the explicit
two-action residual-penalty Boltzmann probability. -/
theorem roundChoiceStrengthPolicy_zero_use (P : Par) (hβ : 0 < P.beta)
    (a g θ R x qH qU : ℝ) :
    roundSoftStrengthPolicy P (roundChoice a g θ R x qH qU) 0 .use =
      Real.exp (roundSoftResidual P (roundChoice a g θ R x qH qU) .use) /
        (Real.exp (roundSoftResidual P (roundChoice a g θ R x qH qU) .hold) +
          Real.exp (roundSoftResidual P (roundChoice a g θ R x qH qU) .use)) := by
  rw [roundSoftStrengthPolicy_zero P hβ]
  change (boltz (roundChoice a g θ R x qH qU).menu
    (roundSoftResidual P (roundChoice a g θ R x qH qU))).toFinsupp .use = _
  rw [boltz_apply (by simp [roundChoice]) _ (by simp [roundChoice])]
  simp [roundChoice]

/-- If `use` has strictly larger slope than `hold`, its probability along the
finite-horizon common-strength path tends to one. -/
theorem tendsto_roundChoiceStrengthPolicy_use_atTop_of_hold_lt (P : Par)
    (hβ : 0 < P.beta) (a g θ R x qH qU : ℝ)
    (h : roundSoftSlope P (roundChoice a g θ R x qH qU) .hold <
      roundSoftSlope P (roundChoice a g θ R x qH qU) .use) :
    Tendsto (fun t => roundSoftStrengthPolicy P
      (roundChoice a g θ R x qH qU) t .use) atTop (𝓝 1) := by
  apply tendsto_roundSoftStrengthPolicy_atTop_of_strict P hβ _
    (by simp [roundChoice]) (by simp [roundChoice])
  intro b _ hbu
  cases b with
  | hold => exact h
  | use => exact (hbu rfl).elim

end SafeAgents.TwoRates.RoundSoftStrengthHomotopy

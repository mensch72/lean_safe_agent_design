import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import SafeAgents.Power.Axioms.SMLevels
import SafeAgents.Power.Axioms.Weighted

/-!
# The aggregate perturbed by `sin (π W)` on the SemiMarkov domain

The counter-model of `SMFirstTheoremPWeighted` (`notes/phase-a-g-semimarkov.md`, Section 3.4;
`Trial/Power/SMLevels.lean`) as an operation on aggregates: `P.sinWeight` adds `sin (π W)` to `P`,
`W` the total weight of the counted humans. With unit weights `W` is a whole number, so the
perturbed aggregate agrees with `P` on every situation with unit weights; the realised weighted
profiles of the two differ by `sin (π W)`, which (Split) keeps (a split keeps the total weight)
and which is continuous in a weight.

* `PPObject.sinWeight`, its values (`SemiMarkovSit.ppv_sinWeight`, `ppv_sinWeight_of_unit`).
* The readings with unit weights: `P.sinWeight` meets every one that `P` meets, (P1a), (P2a),
  (P3a), (P4a), (P5-SC) and (P8-S) among them.
* The weighted readings: (P1a) and (Split) for weighted players and the continuity in a weight
  carry from `P` to `P.sinWeight`.
* `not_both_weightedLogSumForm_sinWeight`: `P` and `P.sinWeight` do not both have the weighted
  log-sum form where one counted human of one power is realised with the weights 1, 2 and 1/2.
-/

namespace SafeAgents

/-! ### The perturbed aggregate -/

/-- **the aggregate perturbed by `sin (π W)`**: `P` plus `sin (π W)`, `W` the sum of the weights
of the record over the humans whose power counts at the state. The rule is that of `P`.

* `P`: the aggregate object (level P) over ℝ that is perturbed

The result is an aggregate object over ℝ. -/
noncomputable def PPObject.sinWeight (P : PPObject ℝ) : PPObject ℝ where
  rule := P.rule
  val := fun {_ _ _ _} W H pr who x =>
    P.val W H pr who x + Real.sin (Real.pi * ((who x).map H.weight).sum)

/-- the value of the perturbed aggregate in a situation.

* `σ`: the situation of the SemiMarkov domain over ℝ
* `P`: the aggregate object (level P) over ℝ
* `x`: the state

The result is `σ.ppv P.sinWeight x = σ.ppv P x + sin (π Σ_{h relevant at x} weight h)`. -/
theorem SemiMarkovSit.ppv_sinWeight (σ : SemiMarkovSit ℝ) (P : PPObject ℝ) (x : σ.X) :
    σ.ppv P.sinWeight x
      = σ.ppv P x + Real.sin (Real.pi * ((σ.H.relevant x).map σ.H.weight).sum) := rfl

/-- `sin (π W)` vanishes when every weight in the list is 1.

* `α`: the movers (implicit)
* `l`: the list of movers
* `w`: the weight of each mover
* `hw`: every mover of `l` has the weight 1

The result is `sin (π Σ_{h ∈ l} w h) = 0`. -/
theorem sin_pi_mul_sum_unit {α : Type} (l : List α) (w : α → ℝ) (hw : ∀ h ∈ l, w h = 1) :
    Real.sin (Real.pi * (l.map w).sum) = 0 := by
  have hs : (l.map w).sum = (l.length : ℝ) := by
    rw [List.map_congr_left hw]
    simp
  rw [hs, mul_comm]
  exact Real.sin_nat_mul_pi _

/-- **with unit weights the perturbed aggregate is the aggregate**.

* `σ`: the situation of the SemiMarkov domain over ℝ
* `P`: the aggregate object (level P) over ℝ
* `hU`: `σ` has unit weights
* `x`: the state

The result is `σ.ppv P.sinWeight x = σ.ppv P x`. -/
theorem ppv_sinWeight_of_unit (σ : SemiMarkovSit ℝ) (P : PPObject ℝ) (hU : σ.Unit) (x : σ.X) :
    σ.ppv P.sinWeight x = σ.ppv P x := by
  rw [σ.ppv_sinWeight, sin_pi_mul_sum_unit _ _ fun h hh => hU x h hh, add_zero]

/-- the race product of two timed situations has unit weights when the first has.

* `σ₁`, `σ₂`: the two timed situations over ℝ
* `μ`, `κ`: the matching of movers and its way back
* `hU`: `σ₁` has unit weights

The result is `(σ₁.par σ₂ μ κ).Unit`. -/
theorem TimedSit.par_unit (σ₁ σ₂ : TimedSit ℝ) (μ : σ₁.S.M → σ₂.S.M) (κ : σ₂.S.M → σ₁.S.M)
    (hU : σ₁.Unit) : (σ₁.par σ₂ μ κ).Unit :=
  HumanModel.par_unitWeights (μ := μ) (κ := κ) (H₂ := σ₂.H) hU

/-! ### The readings with unit weights -/

section Unit

variable (I : IPObject ℝ) (P : PPObject ℝ)

/-- the realised pairs of a profile and an aggregate with unit weights are those of `P`.

* `I`: the individual power object (level I) over ℝ
* `P`: the aggregate object (level P) over ℝ

The result is `SMPPAt I P.sinWeight = SMPPAt I P`. -/
theorem smPPAt_sinWeight : SMPPAt I P.sinWeight = SMPPAt I P := by
  funext m v
  apply propext
  constructor
  · rintro ⟨σ, x, hA, hU, hne, hx, hm, hv⟩
    exact ⟨σ, x, hA, hU, hne, hx, hm, (ppv_sinWeight_of_unit σ P hU x).symm.trans hv⟩
  · rintro ⟨σ, x, hA, hU, hne, hx, hm, hv⟩
    exact ⟨σ, x, hA, hU, hne, hx, hm, (ppv_sinWeight_of_unit σ P hU x).trans hv⟩

/-- (P1a) carries to the perturbed aggregate.

* `I`: the individual power object (level I) over ℝ
* `P`: the aggregate object (level P) over ℝ
* `h`: (P1a) for `P`

The result is (P1a) for `P.sinWeight`. -/
theorem axiomP1aSM_sinWeight (h : AxiomP1aSM I P) : AxiomP1aSM I P.sinWeight := by
  unfold AxiomP1aSM at *
  rw [smPPAt_sinWeight]
  exact h

/-- (P2a) carries to the perturbed aggregate.

* `I`: the individual power object (level I) over ℝ
* `P`: the aggregate object (level P) over ℝ
* `h`: (P2a) for `P`

The result is (P2a) for `P.sinWeight`. -/
theorem axiomP2aSM_sinWeight (h : AxiomP2aSM I P) : AxiomP2aSM I P.sinWeight := by
  unfold AxiomP2aSM at *
  rw [smPPAt_sinWeight]
  exact h

/-- (P3a) carries to the perturbed aggregate.

* `I`: the individual power object (level I) over ℝ
* `P`: the aggregate object (level P) over ℝ
* `h`: (P3a) for `P`

The result is (P3a) for `P.sinWeight`. -/
theorem axiomP3aSM_sinWeight (h : AxiomP3aSM I P) : AxiomP3aSM I P.sinWeight := by
  unfold AxiomP3aSM at *
  rw [smPPAt_sinWeight]
  exact h

/-- (P8-S) carries to the perturbed aggregate: the three situations have unit weights.

* `P`: the aggregate object (level P) over ℝ
* `h`: (P8-S) for `P`

The result is (P8-S) for `P.sinWeight`. -/
theorem axiomP8SSM_sinWeight (h : AxiomP8SSM P) : AxiomP8SSM P.sinWeight := by
  intro σ₁ σ₂ μ κ hh x₁ x₂ hS hU₁ hU₂ hhum
  have e : (σ₁.par σ₂ μ κ).ppv P.sinWeight (x₁, x₂, .fresh)
      = (σ₁.par σ₂ μ κ).ppv P (x₁, x₂, .fresh) :=
    ppv_sinWeight_of_unit _ P (TimedSit.par_unit σ₁ σ₂ μ κ hU₁) _
  have e₁ : σ₁.ppv P.sinWeight x₁ = σ₁.ppv P x₁ := ppv_sinWeight_of_unit _ P hU₁ _
  have e₂ : σ₂.ppv P.sinWeight x₂ = σ₂.ppv P x₂ := ppv_sinWeight_of_unit _ P hU₂ _
  rw [e, e₁, e₂]
  exact h σ₁ σ₂ μ κ hh x₁ x₂ hS hU₁ hU₂ hhum

/-- (P5-SC) carries to the perturbed aggregate: the six situations have unit weights.

* `P`: the aggregate object (level P) over ℝ
* `h`: (P5-SC) for `P`

The result is (P5-SC) for `P.sinWeight`. -/
theorem axiomP5SCSM_sinWeight (h : AxiomP5SCSM P) : AxiomP5SCSM P.sinWeight := by
  intro σ₁ σ₂ μ κ x₁ x₂ σ₁' σ₂' μ' κ' x₁' x₂' k hS hU₁ hU₂ hne hS' hU₁' hU₂' hne' hlen hk hk'
  have e : (σ₁.par σ₂ μ κ).ppv P.sinWeight (x₁, x₂, .fresh)
      = (σ₁.par σ₂ μ κ).ppv P (x₁, x₂, .fresh) :=
    ppv_sinWeight_of_unit _ P (TimedSit.par_unit σ₁ σ₂ μ κ hU₁) _
  have e' : (σ₁'.par σ₂' μ' κ').ppv P.sinWeight (x₁', x₂', .fresh)
      = (σ₁'.par σ₂' μ' κ').ppv P (x₁', x₂', .fresh) :=
    ppv_sinWeight_of_unit _ P (TimedSit.par_unit σ₁' σ₂' μ' κ' hU₁') _
  have e₁ : σ₁.ppv P.sinWeight x₁ = σ₁.ppv P x₁ := ppv_sinWeight_of_unit _ P hU₁ _
  have e₁' : σ₁'.ppv P.sinWeight x₁' = σ₁'.ppv P x₁' := ppv_sinWeight_of_unit _ P hU₁' _
  rw [e, e', e₁, e₁']
  exact h σ₁ σ₂ μ κ x₁ x₂ σ₁' σ₂' μ' κ' x₁' x₂' k hS hU₁ hU₂ hne hS' hU₁' hU₂' hne' hlen hk hk'

/-- (P4a) carries to the perturbed aggregate: the old and the new situation have unit weights.

* `I`: the individual power object (level I) over ℝ
* `P`: the aggregate object (level P) over ℝ
* `h`: (P4a) for `P`

The result is (P4a) for `P.sinWeight`. -/
theorem axiomP4aSM_sinWeight (h : AxiomP4aSM I P) : AxiomP4aSM I P.sinWeight := by
  intro n St Ar Ah Γ _ _ _ M πr πh s hA hU hne ε hε
  obtain ⟨B, hB⟩ := h M πr πh s hA hU hne ε hε
  refine ⟨B, fun {Γ'} menu goals' target' cond' joint' πh' hA' hU' hπ hK hlt => ?_⟩
  have hB' := hB menu goals' target' cond' joint' πh' hA' hU' hπ hK hlt
  convert hB' using 3
  · exact ppv_sinWeight_of_unit _ P hU' _
  · exact ppv_sinWeight_of_unit _ P hU _

end Unit

/-! ### The weighted readings -/

section Weighted

variable (I : IPObject ℝ) (P : PPObject ℝ)

/-- **the realised weighted pairs of the perturbed aggregate**: they are those of `P` with
`sin (π W)` added, `W` the total weight of the profile; in an admissible situation the humans whose
power counts are the counted humans.

* `I`: the individual power object (level I) over ℝ
* `P`: the aggregate object (level P) over ℝ
* `m`: the weighted profile
* `v`: the value

The result is `SMWPPAt I P.sinWeight m v ↔ SMWPPAt I P m (v − sin (π Σ_{(w, _) ∈ m} w))`. -/
theorem smWPPAt_sinWeight (m : Multiset (ℝ × ℝ)) (v : ℝ) :
    SMWPPAt I P.sinWeight m v ↔
      SMWPPAt I P m (v - Real.sin (Real.pi * (m.map Prod.fst).sum)) := by
  have key : ∀ (σ : SemiMarkovSit ℝ) (x : σ.X), σ.Adm →
      ((σ.humans.map fun h => (σ.H.weight h, σ.ipv I h x) : List (ℝ × ℝ)) : Multiset (ℝ × ℝ))
        = m → σ.ppv P.sinWeight x = σ.ppv P x + Real.sin (Real.pi * (m.map Prod.fst).sum) := by
    intro σ x hA hm
    rw [σ.ppv_sinWeight, hA.1.relevant_eq x, ← hm, Multiset.map_coe, Multiset.sum_coe,
      List.map_map]
    rfl
  constructor
  · rintro ⟨σ, x, hA, hP, hne, hx, hm, hv⟩
    refine ⟨σ, x, hA, hP, hne, hx, hm, ?_⟩
    rw [← hv, key σ x hA hm]
    ring
  · rintro ⟨σ, x, hA, hP, hne, hx, hm, hv⟩
    refine ⟨σ, x, hA, hP, hne, hx, hm, ?_⟩
    rw [key σ x hA hm, hv]
    ring

/-- (P1a) for weighted players carries to the perturbed aggregate.

* `I`: the individual power object (level I) over ℝ
* `P`: the aggregate object (level P) over ℝ
* `h`: (P1a) for weighted players for `P`

The result is (P1a) for weighted players for `P.sinWeight`. -/
theorem weightedP1a_sinWeight (h : Weighted.AxiomP1a (SMWPPAt I P)) :
    Weighted.AxiomP1a (SMWPPAt I P.sinWeight) := by
  intro m v v' hv hv'
  have := h m _ _ ((smWPPAt_sinWeight I P m v).1 hv) ((smWPPAt_sinWeight I P m v').1 hv')
  linarith

/-- (Split) carries to the perturbed aggregate: a split keeps the total weight.

* `I`: the individual power object (level I) over ℝ
* `P`: the aggregate object (level P) over ℝ
* `h`: (Split) for `P`

The result is (Split) for `P.sinWeight`. -/
theorem weightedSplit_sinWeight (h : Weighted.AxiomSplit (SMWPPAt I P)) :
    Weighted.AxiomSplit (SMWPPAt I P.sinWeight) := by
  intro m w₁ w₂ x v v' h₁ h₂ hv hv'
  have hw : (((w₁, x) ::ₘ (w₂, x) ::ₘ m).map Prod.fst).sum
      = (((w₁ + w₂, x) ::ₘ m).map Prod.fst).sum := by
    simp only [Multiset.map_cons, Multiset.sum_cons]
    ring
  have := h m w₁ w₂ x _ _ h₁ h₂ ((smWPPAt_sinWeight I P _ v).1 hv)
    ((smWPPAt_sinWeight I P _ v').1 hv')
  rw [hw] at this
  linarith

/-- the continuity in a weight carries to the perturbed aggregate: `sin` is 1-Lipschitz.

* `I`: the individual power object (level I) over ℝ
* `P`: the aggregate object (level P) over ℝ
* `h`: the continuity in a weight for `P`

The result is the continuity in a weight for `P.sinWeight`. -/
theorem axiomPWContSM_sinWeight (h : AxiomPWContSM I P) : AxiomPWContSM I P.sinWeight := by
  intro r w x v hv ε hε
  have hpi := Real.pi_pos
  obtain ⟨δ, hδ, hδv⟩ := h r w x _ ((smWPPAt_sinWeight I P _ v).1 hv) (ε / 2) (by linarith)
  refine ⟨min δ (ε / 2 / Real.pi), lt_min hδ (by positivity), fun w' v' hv' hw => ?_⟩
  have h1 := hδv w' _ ((smWPPAt_sinWeight I P _ v').1 hv') (lt_of_lt_of_le hw (min_le_left _ _))
  have hw2 : |w' - w| < ε / 2 / Real.pi := lt_of_lt_of_le hw (min_le_right _ _)
  have h2 := Real.abs_sin_sub_sin_le (Real.pi * (((w', x) ::ₘ r).map Prod.fst).sum)
    (Real.pi * (((w, x) ::ₘ r).map Prod.fst).sum)
  have h3 : |Real.pi * (((w', x) ::ₘ r).map Prod.fst).sum
      - Real.pi * (((w, x) ::ₘ r).map Prod.fst).sum| = Real.pi * |w' - w| := by
    simp only [Multiset.map_cons, Multiset.sum_cons]
    rw [show Real.pi * (w' + (r.map Prod.fst).sum) - Real.pi * (w + (r.map Prod.fst).sum)
      = Real.pi * (w' - w) by ring, abs_mul, abs_of_pos hpi]
  have h4 : Real.pi * |w' - w| < ε / 2 := by
    have := mul_lt_mul_of_pos_left hw2 hpi
    rwa [mul_div_cancel₀ _ hpi.ne'] at this
  rw [abs_lt] at h1 ⊢
  rw [h3] at h2
  rw [abs_le] at h2
  constructor <;> linarith [h2.1, h2.2, h1.1, h1.2]

end Weighted

/-! ### The weighted log-sum form is not kept -/

/-- **the aggregate and its perturbation do not both have the weighted log-sum form** where one
counted human of one power `x₀` is realised with the weights 1, 2 and 1/2: on the profile
`{(w, x₀)}` the two forms differ by `(κ₀ − κ₁) ld w + c` for constants `κ₀, κ₁, c`, which is 0 at
`w = 1` and `w = 2` but should be `sin (π/2) = 1` at `w = 1/2`.

* `I`: the individual power object (level I) over ℝ
* `P`: the aggregate object (level P) over ℝ
* `hP`: `P` has the weighted log-sum form
* `hP'`: `P.sinWeight` has the weighted log-sum form
* `x₀`: the power of the human
* `v₁`, `v₂`, `v₃`: the aggregates of `P` at the three profiles
* `h₁`, `h₂`, `h₃`: the profiles `{(1, x₀)}`, `{(2, x₀)}` and `{(1/2, x₀)}` are realised with the
  aggregates `v₁`, `v₂` and `v₃` of `P`

The result is `False`. -/
theorem not_both_weightedLogSumForm_sinWeight (I : IPObject ℝ) (P : PPObject ℝ)
    (hP : SMPPWeightedLogSumForm I P) (hP' : SMPPWeightedLogSumForm I P.sinWeight) (x₀ : ℝ)
    {v₁ v₂ v₃ : ℝ} (h₁ : SMWPPAt I P {((1 : ℝ), x₀)} v₁) (h₂ : SMWPPAt I P {((2 : ℝ), x₀)} v₂)
    (h₃ : SMWPPAt I P {((1 / 2 : ℝ), x₀)} v₃) : False := by
  obtain ⟨κ₀, ξ₀, -, -, hf₀⟩ := hP
  obtain ⟨κ₁, ξ₁, -, -, hf₁⟩ := hP'
  have lift : ∀ (w v : ℝ), SMWPPAt I P {(w, x₀)} v →
      SMWPPAt I P.sinWeight {(w, x₀)} (v + Real.sin (Real.pi * w)) := by
    intro w v hv
    refine (smWPPAt_sinWeight I P _ _).2 ?_
    simpa using hv
  have hpos : ∀ ξ : ℝ, 0 < (2 : ℝ) ^ (-(ξ * x₀)) := fun ξ => by positivity
  have ev : ∀ (κ ξ w v : ℝ), 0 < w →
      v = -κ * Real.logb 2 (({(w, x₀)} : Multiset (ℝ × ℝ)).map
        fun p => p.1 * (2 : ℝ) ^ (-(ξ * p.2))).sum →
      v = -κ * (Real.logb 2 w + Real.logb 2 ((2 : ℝ) ^ (-(ξ * x₀)))) := by
    intro κ ξ w v hw hv
    rw [hv, Multiset.map_singleton, Multiset.sum_singleton,
      Real.logb_mul hw.ne' (hpos ξ).ne']
  have e₁ := ev κ₀ ξ₀ 1 v₁ one_pos (hf₀ _ _ h₁)
  have e₂ := ev κ₀ ξ₀ 2 v₂ two_pos (hf₀ _ _ h₂)
  have e₃ := ev κ₀ ξ₀ (1 / 2) v₃ (by norm_num) (hf₀ _ _ h₃)
  have f₁ := ev κ₁ ξ₁ 1 _ one_pos (hf₁ _ _ (lift 1 v₁ h₁))
  have f₂ := ev κ₁ ξ₁ 2 _ two_pos (hf₁ _ _ (lift 2 v₂ h₂))
  have f₃ := ev κ₁ ξ₁ (1 / 2) _ (by norm_num) (hf₁ _ _ (lift (1 / 2) v₃ h₃))
  have s₁ : Real.sin (Real.pi * 1) = 0 := by rw [mul_one, Real.sin_pi]
  have s₂ : Real.sin (Real.pi * 2) = 0 := by
    rw [mul_comm]
    exact_mod_cast Real.sin_nat_mul_pi 2
  have s₃ : Real.sin (Real.pi * (1 / 2)) = 1 := by
    rw [mul_one_div, Real.sin_pi_div_two]
  have l₁ : Real.logb 2 (1 : ℝ) = 0 := Real.logb_one
  have l₂ : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one one_lt_two
  have l₃ : Real.logb 2 (1 / 2 : ℝ) = -1 := by
    rw [one_div, Real.logb_inv, l₂]
  rw [s₁] at f₁
  rw [s₂] at f₂
  rw [s₃] at f₃
  rw [l₁] at e₁ f₁
  rw [l₂] at e₂ f₂
  rw [l₃] at e₃ f₃
  nlinarith [e₁, e₂, e₃, f₁, f₂, f₃]

end SafeAgents

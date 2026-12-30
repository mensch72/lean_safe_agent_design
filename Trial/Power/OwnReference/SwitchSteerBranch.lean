import Trial.Power.OwnReference.SwitchSteerOwn
import Trial.Power.OwnReference.SwitchOwnTopological

namespace SafeAgents.Constrained.SwitchOwn

open SafeAgents.Constrained SafeAgents.Constrained.Proposal SafeAgents.FunctionalRules
open SafeAgents.SwitchOwnTopological

variable {κ : ℕ} {ε : ℝ}

/-- On the unit interval the measure `measure changeStop κ ε` is nonnegative, so the
abstract charge with `A₁ = 0` vanishes. -/
lemma delta_changeStop_eq (hε : 0 < ε) (hε1 : ε ≤ 1) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    SwitchOwnTopological.delta (fullDeficit κ ε) 0 (measure changeStop κ ε) x =
      -scalarShortfall κ ε x := by
  have hMnonneg : 0 ≤ measure changeStop κ ε x :=
    measure_changeStop_nonneg κ hε hε1 hx
  unfold SwitchOwnTopological.delta SwitchOwnTopological.charge scalarShortfall
  rw [max_eq_left (by linarith : (0 : ℝ) - measure changeStop κ ε x ≤ 0), zero_sub]

/-- The abstract scalar map with `A₀ = fullDeficit`, `A₁ = 0` and `M = measure` is the
concrete steerability map `scalarNext`. -/
lemma next_changeStop_eq (hε : 0 < ε) (hε1 : ε ≤ 1) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (b : ℝ) :
    SwitchOwnTopological.next b (fullDeficit κ ε) 0 (measure changeStop κ ε) x =
      scalarNext b κ ε x := by
  rw [SwitchOwnTopological.next, delta_changeStop_eq hε hε1 hx]
  unfold scalarNext logistic
  rw [mul_neg, Real.exp_neg]

/-- **The steerability own-reference fixed-point set on the switch has a connected branch
from `b = 0` to `b → ∞`.**  For the switch `changeStop` with own steerability reference
`steer = cap = unprevented`, the connected component of the bounded fixed-point set of the
scalar equation through `(0, 1/2)` has strength projection exactly `[0, ∞)`. -/
theorem switch_steer_fst_connectedComponentIn_graph (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Prod.fst '' connectedComponentIn
        (SwitchOwnTopological.graph (fullDeficit κ ε) 0 (measure changeStop κ ε)) (0, 1 / 2) =
      Set.Ici 0 := by
  apply SwitchOwnTopological.fst_connectedComponentIn_graph
  · exact (continuous_measure_changeStop κ hε).continuousOn
  · intro x hx y hy hxy
    rw [delta_changeStop_eq hε hε1 ⟨by linarith [hx.1], hx.2⟩,
      delta_changeStop_eq hε hε1 ⟨by linarith [hy.1], hy.2⟩]
    have hmono := scalarShortfall_monotoneOn (κ := κ) (ε := ε) hε
      ⟨by linarith [hx.1], hx.2⟩ ⟨by linarith [hy.1], hy.2⟩ hxy
    linarith
  · intro x hx
    rw [delta_changeStop_eq hε hε1 hx]
    have hnonneg := scalarShortfall_nonneg (κ := κ) (ε := ε) x
    linarith

/-- The fixed points of the abstract graph are exactly the scalar own-reference fixed points
of the steerability equation. -/
lemma fixedPoint_changeStop_iff (hε : 0 < ε) (hε1 : ε ≤ 1) {b x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    SwitchOwnTopological.FixedPoint b (fullDeficit κ ε) 0 (measure changeStop κ ε) x ↔
      ScalarFixedPoint b κ ε x := by
  unfold SwitchOwnTopological.FixedPoint ScalarFixedPoint
  rw [next_changeStop_eq hε hε1 hx]

end SafeAgents.Constrained.SwitchOwn

import Trial.Rules.RoughGrowsLeast
import Trial.Rules.RoughFixedGrows

/-!
# Sharpness of `near_power` for the uniform rule

At `β = 0`, consistent behaviours agree wherever the robot moves.  The power bound therefore
reduces to the fixed-behaviour bound `ε₀ + n * ε`.  We prove both the upper bound for arbitrary
hierarchies and its optimality on the one-action worlds used by `fixedBounds_iff`.
-/

namespace SafeAgents.Rough.ZeroBeta

open Hierarchy Constrained Finset

variable {H A Ar ι : Type} {St : ι → Type} {N N' : OpenHier H A Ar ι St} {ε ε₀ : ℝ}

/-- At zero softness, `powerSharp` is exactly the fixed-behaviour bound. -/
theorem powerSharp_of_beta_eq_zero {m : MetricPar} (hβ : m.β = 0) (ε ε₀ : ℝ) :
    ∀ n, powerSharp m ε ε₀ n = ε₀ + n * ε
  | 0 => by rw [powerSharp_zero]; ring
  | n + 1 => by
    rw [powerSharp_succ, powerSharp_of_beta_eq_zero hβ ε ε₀ n, hβ]
    push_cast
    ring

/-- At zero softness, two consistent behaviours are identical at every move. -/
theorem consistent_eq_of_beta_eq_zero [Fintype H] (h : Near N N' ε ε₀)
    (hβ : N.par.β = 0) {p p' : Sit ι St → Ar → ℝ} (hc : N.Consistent p)
    (hc' : N'.Consistent p') {s : Sit ι St} (hs : N.Moves s) : p s = p' s := by
  funext a
  rw [consistent_soft hc hs, consistent_soft hc' ((h.moves s).2 hs),
    h.menuAt s, h.par, hβ]
  simp [softRule]

/-- For the uniform rule, `near_power` has the fixed-behaviour bound `ε₀ + n * ε`. -/
theorem near_power_of_beta_eq_zero [Fintype H] [Nonempty H] (h : Near N N' ε ε₀)
    (hN : N.Ok) (hN' : N'.Ok) (hS : N.Sound) (hS' : N'.Sound)
    (hξ : 0 < N.par.ξ) (hη : 0 < N.par.η) (hβ : N.par.β = 0)
    (hε : 0 ≤ ε) (h0 : 0 ≤ ε₀) {p p' : Sit ι St → Ar → ℝ}
    (hc : N.Consistent p) (hc' : N'.Consistent p') (s : Sit ι St) :
    |N.P p s - N'.P p' s| ≤ ε₀ + N.base.rank s * ε := by
  have hp : N.Laws p := consistent_laws hN hc
  have hagree : ∀ t, N'.Moves t → N'.base.rank t < N'.base.rank s + 1 → p t = p' t := by
    intro t ht _
    exact consistent_eq_of_beta_eq_zero h hβ hc hc' ((h.moves t).1 ht)
  have hP : N'.P p s = N'.P p' s :=
    OpenHier.P_congr hN' hagree s (Nat.lt_succ_self _)
  rw [← hP]
  exact (near_fixed h hN hN' hS hS' hξ hη hε h0 hp s).2.1

/-- In a hierarchy with one robot action, every law is consistent when `β = 0`. -/
theorem consistent_of_laws_unit [Fintype H] {N : OpenHier H A Unit ι St}
    (hN : N.Ok) (hβ : N.par.β = 0) {p : Sit ι St → Unit → ℝ}
    (hp : N.Laws p) : N.Consistent p := by
  rw [OpenHier.consistent_iff hN]
  intro s hs
  refine ⟨hp s hs, ?_⟩
  intro a ha
  cases a
  have hne : (N.base.menuAt s).Nonempty := hN.menu s hs.1 hs.2
  have huniv : N.base.menuAt s = Finset.univ := by
    apply Finset.eq_univ_iff_forall.2
    intro x
    cases x
    obtain ⟨y, hy⟩ := hne
    cases y
    exact hy
  have hsum := (hp s hs).2.2
  rw [huniv] at hsum
  simp [OpenHier.noteRule, huniv, hβ] at hsum ⊢
  exact hsum

/-- Numerical power bounds valid for all consistent behaviours on the one-person, one-model,
one-action worlds of `RoughFixedGrows`. -/
def RulePowerBounds (m : MetricPar) (ε ε₀ : ℝ) (F : ℕ → ℝ) : Prop :=
  ∀ N N' : OpenHier Unit Unit Unit Unit PlaceSt, N.par = m → Near N N' ε ε₀ → N.Ok →
    N'.Ok → N.Sound → N'.Sound → (∀ s, Upto (m.η * ε₀) (N.edgeVL s) (N'.edgeVL s)) →
    ∀ p p', N.Consistent p → N'.Consistent p' → ∀ s,
      |N.P p s - N'.P p' s| ≤ F (N.base.rank s)

/-- **The least power bound for the uniform rule.** On the one-action test worlds, a numerical
bound works for all consistent behaviours exactly when it majorises `ε₀ + n * ε`.  The lower-bound
direction is inherited from `fixedBounds_iff`; the upper-bound direction is
`near_power_of_beta_eq_zero`. -/
theorem rulePowerBounds_iff {m : MetricPar} (hζ : 0 < m.ζ) (hξ : 0 < m.ξ)
    (hη : 0 < m.η) (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (hβ : m.β = 0)
    (hε : 0 ≤ ε) (h0 : 0 ≤ ε₀) {F : ℕ → ℝ} :
    RulePowerBounds m ε ε₀ F ↔ ∀ n : ℕ, ε₀ + n * ε ≤ F n := by
  constructor
  · intro hB
    have hFixed : FixedBounds m ε ε₀ (lasting m ε ε₀) F := by
      intro N N' hpar hNear hN hN' hS hS' hL p hp s
      have hβN : N.par.β = 0 := by rw [hpar]; exact hβ
      have hβN' : N'.par.β = 0 := by rw [hNear.par, hpar]; exact hβ
      have hξN : 0 < N.par.ξ := by rw [hpar]; exact hξ
      have hηN : 0 < N.par.η := by rw [hpar]; exact hη
      have hc : N.Consistent p := consistent_of_laws_unit hN hβN hp
      have hc' : N'.Consistent p :=
        consistent_of_laws_unit hN' hβN' (hNear.laws.2 hp)
      constructor
      · have hL' : ∀ t, Upto (N.par.η * ε₀) (N.edgeVL t) (N'.edgeVL t) := by
          intro t
          rw [hpar]
          exact hL t
        have hlast := near_lasting hNear hL' hN hN' hS hS' hξN hηN hε h0 hp s
        rw [hpar] at hlast
        exact hlast
      · exact hB N N' hpar hNear hN hN' hS hS' hL p p hc hc' s
    intro n
    exact ((fixedBounds_iff hζ hξ hη hp₀ hω hε h0).1 hFixed n).2
  · intro hF N N' hpar hNear hN hN' hS hS' hL p p' hc hc' s
    have hβN : N.par.β = 0 := by rw [hpar]; exact hβ
    have hξN : 0 < N.par.ξ := by rw [hpar]; exact hξ
    have hηN : 0 < N.par.η := by rw [hpar]; exact hη
    exact (near_power_of_beta_eq_zero hNear hN hN' hS hS' hξN hηN hβN hε h0 hc hc' s).trans
      (hF (N.base.rank s))

/-- `powerSharp` is itself a valid bound on the test worlds when `β = 0`. -/
theorem rulePowerBounds_powerSharp {m : MetricPar} (hζ : 0 < m.ζ) (hξ : 0 < m.ξ)
    (hη : 0 < m.η) (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (hβ : m.β = 0)
    (hε : 0 ≤ ε) (h0 : 0 ≤ ε₀) :
    RulePowerBounds m ε ε₀ (powerSharp m ε ε₀) := by
  apply (rulePowerBounds_iff hζ hξ hη hp₀ hω hβ hε h0).2
  intro n
  rw [powerSharp_of_beta_eq_zero hβ]

/-- `powerSharp` itself is valid, and every valid numerical bound is nowhere below it, when
`β = 0`.  Thus the open sharpness question has a positive answer in the uniform-rule regime. -/
theorem powerSharp_least_of_beta_eq_zero {m : MetricPar} (hζ : 0 < m.ζ) (hξ : 0 < m.ξ)
    (hη : 0 < m.η) (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (hβ : m.β = 0)
    (hε : 0 ≤ ε) (h0 : 0 ≤ ε₀) {F : ℕ → ℝ} (hF : RulePowerBounds m ε ε₀ F) (n : ℕ) :
    powerSharp m ε ε₀ n ≤ F n := by
  rw [powerSharp_of_beta_eq_zero hβ]
  exact (rulePowerBounds_iff hζ hξ hη hp₀ hω hβ hε h0).1 hF n

end SafeAgents.Rough.ZeroBeta

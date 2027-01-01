import Trial.Rules.RoughZeroBetaMissing
import Trial.Rules.RoughSoftMissingZeroBeta

/-!
# Soft-rule bounds on one-action hierarchies, for arbitrary softness

A singleton robot menu forces every law to be the soft rule, independently of `β`.
Consequently the fixed-behaviour corridor bounds remain lower bounds for soft-rule
bounds at every `β`, and are exact on the one-action test class.
-/

namespace SafeAgents.Rough.UnitSoft

open Hierarchy Constrained OpenHier Finset
open SafeAgents.Rough.ZeroBetaMissing

variable {H A ι : Type} {St : ι → Type} {N : OpenHier H A Unit ι St}

/-- On a singleton robot menu every law is consistent for every softness. -/
theorem consistent_of_laws_unit [Fintype H] (hN : N.Ok) {p : Sit ι St → Unit → ℝ}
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
  simp [OpenHier.noteRule, huniv] at hsum ⊢
  exact hsum

/-- Two laws on a one-action hierarchy agree at every move, for every softness. -/
theorem laws_unit_eq [Fintype H] (hN : N.Ok) {p p' : Sit ι St → Unit → ℝ}
    (hp : N.Laws p) (hp' : N.Laws p') {s : Sit ι St} (hs : N.Moves s) : p s = p' s := by
  have hc := consistent_of_laws_unit hN hp
  have hc' := consistent_of_laws_unit hN hp'
  funext a
  rw [consistent_soft hc hs, consistent_soft hc' hs]
  cases a
  have hne : (N.base.menuAt s).Nonempty := hN.menu s hs.1 hs.2
  have huniv : N.base.menuAt s = Finset.univ := by
    apply Finset.eq_univ_iff_forall.2
    intro x
    cases x
    obtain ⟨y, hy⟩ := hne
    cases y
    exact hy
  simp [softRule, huniv]
  rw [div_self (Real.rpow_pos_of_pos two_pos _).ne',
    div_self (Real.rpow_pos_of_pos two_pos _).ne']

variable {m : MetricPar} {δ : ℝ}

/-- On the one-action test class, independent soft policies give exactly the same
numerical bounds as one fixed law, regardless of `β`. -/
theorem softMissingBound_unit_iff_missingBound (h0 : 0 ≤ δ) (h1 : δ < 1) {E : ℕ → ℝ} :
    SoftMissingBound m δ E ↔ MissingBound m δ E := by
  constructor
  · intro hB N N' p hm hN hN' hS hS' hp hw s
    have hstep := hw.stepNear hN hS hS' hp le_rfl h0 h1
    have hp' : N'.Laws p := hstep.laws.2 hp
    exact hB N N' p p hm hN hN' hS hS'
      (consistent_of_laws_unit hN hp) (consistent_of_laws_unit hN' hp') hw s
  · intro hB N N' p p' hm hN hN' hS hS' hc hc' hw s
    have hp := consistent_laws hN hc
    have hp' := consistent_laws hN' hc'
    have hstep := hw.stepNear hN hS hS' hp le_rfl h0 h1
    have hpN' : N'.Laws p := hstep.laws.2 hp
    have hagree : ∀ t, N'.Moves t → N'.base.rank t < N'.base.rank s + 1 → p t = p' t := by
      intro t ht _
      exact laws_unit_eq hN' hpN' hp' ht
    have hV : ∀ j, N'.V p j s = N'.V p' j s := fun j =>
      OpenHier.V_congr hN' j hagree s (Nat.lt_succ_self _)
    have h := hB N N' p hm hN hN' hS hS' hp hw s
    rwa [hV ()] at h

/-- The same identification for misplaced chance on one-action hierarchies. -/
theorem softMisplacedBound_unit_iff_misplacedBound (hη : 0 < m.η)
    (h0 : 0 ≤ δ) (h1 : δ < 1) {E : ℕ → ℝ} :
    SoftMisplacedBound m δ E ↔ MisplacedBound m δ E := by
  constructor
  · intro hB N N' p hm hN hN' hS hS' hp hw s
    have hηN : 0 < N.par.η := by rw [hm]; exact hη
    have hstep := hw.stepNear hN hS hS' hηN hp h0 h1
    have hp' : N'.Laws p := hstep.laws.2 hp
    exact hB N N' p p hm hN hN' hS hS'
      (consistent_of_laws_unit hN hp) (consistent_of_laws_unit hN' hp') hw s
  · intro hB N N' p p' hm hN hN' hS hS' hc hc' hw s
    have hp := consistent_laws hN hc
    have hp' := consistent_laws hN' hc'
    have hηN : 0 < N.par.η := by rw [hm]; exact hη
    have hstep := hw.stepNear hN hS hS' hηN hp h0 h1
    have hpN' : N'.Laws p := hstep.laws.2 hp
    have hagree : ∀ t, N'.Moves t → N'.base.rank t < N'.base.rank s + 1 → p t = p' t := by
      intro t ht _
      exact laws_unit_eq hN' hpN' hp' ht
    have hV : ∀ j, N'.V p j s = N'.V p' j s := fun j =>
      OpenHier.V_congr hN' j hagree s (Nat.lt_succ_self _)
    have h := hB N N' p hm hN hN' hS hS' hp hw s
    rwa [hV ()] at h

/-- **Exact least bounds on the one-action missing-waypoint class for every `β`.** -/
theorem softMissingBound_unit_iff (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η)
    (hp : 0 < m.p₀) (hω : 0 < m.ωr) (h0 : 0 ≤ δ) (h1 : δ < 1) {E : ℕ → ℝ} :
    SoftMissingBound m δ E ↔ ∀ n : ℕ, n * (bitsLost δ / m.ζ) ≤ E n := by
  rw [softMissingBound_unit_iff_missingBound h0 h1]
  exact missingBound_iff hζ hξ hη hp hω h0 h1

/-- **Exact least bounds on the one-action misplaced-chance class for every `β`.** -/
theorem softMisplacedBound_unit_iff (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η)
    (hp : 0 < m.p₀) (hω : 0 < m.ωr) (h0 : 0 ≤ δ) (h1 : δ < 1) {E : ℕ → ℝ} :
    SoftMisplacedBound m δ E ↔ ∀ n : ℕ, n * (bitsLost δ / min m.ζ 1) ≤ E n := by
  rw [softMisplacedBound_unit_iff_misplacedBound hη h0 h1]
  exact misplacedBound_iff hζ hξ hη hp hω h0 h1

/-- Every all-hierarchy soft-rule missing-waypoint bound majorises the fixed linear
bound, at arbitrary `β`. -/
theorem softMissingBoundsAll_lower (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η)
    (hp : 0 < m.p₀) (hω : 0 < m.ωr) (h0 : 0 ≤ δ) (h1 : δ < 1) {E : ℕ → ℝ}
    (hB : SafeAgents.Rough.SoftMissingZeroBeta.SoftMissingBoundsAll m δ E) :
    ∀ n : ℕ, n * (bitsLost δ / m.ζ) ≤ E n := by
  apply (softMissingBound_unit_iff hζ hξ hη hp hω h0 h1).1
  intro N N' p p' hm hN hN' hS hS' hc hc' hw s
  exact hB Unit Bool Unit Unit (fun _ => ℕ) N N' p p' hm hN hN' hS hS' hc hc' hw s ()

/-- Every all-hierarchy soft-rule misplaced-chance bound majorises the fixed linear
bound, at arbitrary `β`. -/
theorem softMisplacedBoundsAll_lower (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η)
    (hp : 0 < m.p₀) (hω : 0 < m.ωr) (h0 : 0 ≤ δ) (h1 : δ < 1) {E : ℕ → ℝ}
    (hB : SafeAgents.Rough.SoftMissingZeroBeta.SoftMisplacedBoundsAll m δ E) :
    ∀ n : ℕ, n * (bitsLost δ / min m.ζ 1) ≤ E n := by
  apply (softMisplacedBound_unit_iff hζ hξ hη hp hω h0 h1).1
  intro N N' p p' hm hN hN' hS hS' hc hc' hw s
  exact hB Unit Bool Unit Unit (fun _ => ℕ) N N' p p' hm hN hN' hS hS' hc hc' hw s ()

end SafeAgents.Rough.UnitSoft

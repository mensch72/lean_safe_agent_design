import Trial.Rules.HierViews

/-!
# Births to come in whole plays with chance

The lack of power over a whole play adds up what each person lacks at each time
(`Trial/Rules/HierViews.lean`). If persons and times are put together with the same exponent,
`η = ξ`, it is a sum over persons.

* `OpenHier.part`: the part of one person in the lack of power over time. **`OpenHier.long_parts`**,
  **`OpenHier.after_parts`**: the whole is the sum of the parts, for every behaviour, in every
  situation, after every action, on every hierarchy of models, with chance.
* **`OpenHier.part_waits`**: as long as a person does not count, for example before the birth, his
  or her part is the mean of the later part, discounted by the time until then.

So for `η = ξ` a robot compares births to come by their mean discounted parts, person by person. All
conflicts for groups that would be born at one moment (`Trial/Power/BirthsAhead.lean`) are special
cases. For `η ≠ ξ` the parts of persons who live at the same time depend on each other.
-/

namespace SafeAgents

open Hierarchy Constrained Finset

open HierProposal (meanAct)

namespace OpenHier

variable {H A Ar ι : Type} {St : ι → Type}

/-- **The part of one person** in the lack of power over time.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy of models
* `hN`: the hierarchy is well formed: every step leads to a lower rank
* `t`: the term of each person, for the situation of the judgement, the person, the situation that
  is judged, and the power
* `len`: how long the last situation counts
* `h`: the person

The result is a way to measure the lack of power. -/
noncomputable def part (N : OpenHier H A Ar ι St) (hN : N.Ok)
    (t : Sit ι St → H → Sit ι St → ℝ → ℝ) (len : Sit ι St → ℝ) (h : H) : N.Lack where
  low p s u := t s h u (levelI N.par.ζ (N.V p h u))
  edge s u := t s h u (levelI N.par.ζ (N.edgeV h u)) * len u
  later p p' k hp s u hu := by simp only [V_congr hN _ hp u hu]

/-- The mean of a sum is the sum of the means.

* `H`, `X`: the results, and the persons (implicit)
* `[Fintype H]`: finitely many players
* `μ`: a finite measure
* `f`: a number for each person and each result

The result is an equation. -/
theorem expect_sum_all {X : Type} [Fintype H] (μ : Meas ℝ X) (f : H → X → ℝ) :
    Meas.expect μ (fun x => ∑ h, f h x) = ∑ h, Meas.expect μ (f h) := by
  simp only [Meas.expect, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_comm

variable {N : OpenHier H A Ar ι St}

/-- **The parts add up**: for `η = ξ` the lack of power over a whole play is the sum of the parts of
the persons.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `[Fintype H]`: finitely many players
* `hN`: the hierarchy is well formed: every step leads to a lower rank
* `h1`: persons and times are put together with the same exponent
* `h0`: this exponent is not 0
* `t`: the term of each person, for the situation of the judgement, the person, the situation that
  is judged, and the power
* `len`: how long the last situation counts
* `p`: the robot's behaviour
* `s`: the situation of the judgement
* `u`: the situation that is judged

The result is an equation. -/
theorem long_parts [Fintype H] (hN : N.Ok) (h1 : N.par.η = N.par.ξ) (h0 : N.par.ξ ≠ 0)
    (t : Sit ι St → H → Sit ι St → ℝ → ℝ) (len : Sit ι St → ℝ) (p : Sit ι St → Ar → ℝ)
    (s u : Sit ι St) :
    (N.byTerm hN t len).long p s u = ∑ h, (N.part hN t len h).long p s u := by
  have e : N.par.η / N.par.ξ = 1 := by rw [h1, div_self h0]
  refine hier_induction hN (T := fun u => (N.byTerm hN t len).long p s u =
    ∑ h, (N.part hN t len h).long p s u) (fun u μ hμ ih => ?_) (fun u hu he => ?_)
    (fun u hu ih => ?_) u
  · rw [Lack.long_hand _ hN p s hμ]
    simp only [Lack.long_hand _ hN p s hμ]
    rw [← expect_sum_all]
    exact Meas.expect_congr ih
  · rw [Lack.long_edge _ p s hu he]
    simp only [Lack.long_edge _ p s hu he]
    show (∑ h, t s h u _) ^ (N.par.η / N.par.ξ) * len u = ∑ h, t s h u _ * len u
    rw [e, Real.rpow_one, Finset.sum_mul]
  · match u, hu, ih with
    | [], hu, _ => exact absurd hu.2 (by simp [atEdge])
    | ix :: up, hu, ih =>
      rw [Lack.long_move _ hN p s hu.1 hu.2]
      simp only [Lack.long_move _ hN p s hu.1 hu.2]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [← Finset.mul_sum, ← expect_sum_all]
      refine congrArg (p (ix :: up) a * ·) (Meas.expect_congr fun m hm => ?_)
      rw [ih _ (hN.act ix.1 ix.2 up hu.1 hu.2 a ha m hm), Finset.sum_add_distrib,
        ← Finset.sum_mul, ← Finset.mul_sum]
      show (∑ h, t s h (ix :: up) _) ^ (N.par.η / N.par.ξ) * _ + _ = _
      rw [e, Real.rpow_one]
      rfl

/-- **The parts add up after each action, too.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `[Fintype H]`, `hN`, `h1`, `h0`, `t`, `len`, `p`, `s`: as in `long_parts`
* `a`: the action

The result is an equation. -/
theorem after_parts [Fintype H] (hN : N.Ok) (h1 : N.par.η = N.par.ξ) (h0 : N.par.ξ ≠ 0)
    (t : Sit ι St → H → Sit ι St → ℝ → ℝ) (len : Sit ι St → ℝ) (p : Sit ι St → Ar → ℝ)
    (s : Sit ι St) (a : Ar) :
    (N.byTerm hN t len).after p s a = ∑ h, (N.part hN t len h).after p s a := by
  match s with
  | [] => exact (Finset.sum_const_zero).symm
  | ix :: up =>
    show Meas.expect _ _ = ∑ h, Meas.expect _ _
    rw [← expect_sum_all]
    exact Meas.expect_congr fun m _ => long_parts hN h1 h0 t len p _ _

/-- **Before the birth**: as long as a person does not count, his or her part is the mean of the
later part, discounted by the time until then.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `hN`: the hierarchy is well formed: every step leads to a lower rank
* `t`, `h0`: the term of each person; the one of this person is 0 in the present situation
* `len`: how long the last situation counts
* `h`: the person (implicit)
* `p`: the robot's behaviour
* `s`: the situation of the judgement
* `ix`, `up`: the present state of the running model, and the states of the chain above (implicit)
* `hs`: the robot moves there

The result is an equation. -/
theorem part_waits (hN : N.Ok) {t : Sit ι St → H → Sit ι St → ℝ → ℝ} (len : Sit ι St → ℝ) {h : H}
    (p : Sit ι St → Ar → ℝ) (s : Sit ι St) {ix : Σ i, St i} {up : Sit ι St}
    (hs : N.Moves (ix :: up)) (h0 : ∀ x, t s h (ix :: up) x = 0) :
    (N.part hN t len h).long p s (ix :: up) =
      meanAct (N.base.menuAt (ix :: up)) (p (ix :: up)) fun a =>
        Meas.expect ((N.base.model ix.1).moveLawOf ix.2 a) fun m =>
          expFactor N.par.ωr m.1 * (N.part hN t len h).long p s ((⟨ix.1, m.2⟩ : Σ i, St i) :: up) :=
              by
  rw [Lack.long_move _ hN p s hs.1 hs.2]
  refine Finset.sum_congr rfl fun a _ => congrArg (p (ix :: up) a * ·)
    (Meas.expect_congr fun m _ => ?_)
  show t s h (ix :: up) _ * _ + _ = _
  rw [h0, zero_mul, zero_add]

end OpenHier

end SafeAgents

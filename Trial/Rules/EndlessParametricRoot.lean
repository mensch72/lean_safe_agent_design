import Mathlib

/-!
# Continuous dependence of a unique positive root on a parameter

A scalar equation `f x u = 0` with a strictly monotone left side in the unknown `u > 0`
has at most one positive root.  If it has one for every parameter `x`, that root is
continuous in `x` wherever `f` is jointly continuous.  The proof is elementary: at a
root `u₀`, strict monotonicity gives opposite strict signs at `u₀ - δ` and `u₀ + δ`,
these strict signs persist for nearby parameters, and the intermediate value theorem
(here: mere existence of a root plus monotonicity) traps the root in that interval.
-/

namespace SafeAgents.OpenHier.ParametricRoot

open Filter Set
open scoped Topology

variable {X : Type} [TopologicalSpace X]

/-- **A unique positive root of a strictly monotone scalar equation depends continuously on
the parameter.**  The parameter domain is an open set `U`; `f x` is strictly increasing on
the positive reals for every `x ∈ U`. -/
theorem continuousOn_of_unique_root_mono {U : Set X} (hU : IsOpen U)
    {f : X → ℝ → ℝ}
    (hf : ContinuousOn (fun z : X × ℝ => f z.1 z.2) (U ×ˢ Set.Ioi 0))
    (hmono : ∀ x ∈ U, StrictMonoOn (f x) (Set.Ioi 0))
    {r : X → ℝ} (hr : ∀ x ∈ U, 0 < r x) (hroot : ∀ x ∈ U, f x (r x) = 0) :
    ContinuousOn r U := by
  intro x0 hx0
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  have hu0 : 0 < r x0 := hr x0 hx0
  let δ : ℝ := min ε (r x0 / 2)
  have hδpos : 0 < δ := lt_min hε (by linarith)
  have hδeps : δ ≤ ε := min_le_left _ _
  have hδhalf : δ ≤ r x0 / 2 := min_le_right _ _
  let um : ℝ := r x0 - δ
  let up : ℝ := r x0 + δ
  have hum : 0 < um := by dsimp [um]; linarith
  have hup : 0 < up := by dsimp [up]; linarith
  have hltm : um < r x0 := by dsimp [um]; linarith
  have hltp : r x0 < up := by dsimp [up]; linarith
  have hneg : f x0 um < 0 := by
    have h := hmono x0 hx0 hum hu0 hltm
    rw [hroot x0 hx0] at h
    exact h
  have hpos : 0 < f x0 up := by
    have h := hmono x0 hx0 hu0 hup hltp
    rw [hroot x0 hx0] at h
    exact h
  have hcont_u : ∀ u : ℝ, 0 < u → ContinuousWithinAt (fun x => f x u) U x0 := by
    intro u hu
    have hopen : IsOpen (U ×ˢ (Set.Ioi (0 : ℝ))) := hU.prod isOpen_Ioi
    have hmem : (x0, u) ∈ U ×ˢ (Set.Ioi (0 : ℝ)) := ⟨hx0, hu⟩
    have h1 : ContinuousAt (fun z : X × ℝ => f z.1 z.2) (x0, u) :=
      hf.continuousAt (hopen.mem_nhds hmem)
    have h2 : ContinuousAt (fun x : X => (x, u)) x0 :=
      continuousAt_id.prodMk continuousAt_const
    have h3 : ContinuousAt (fun x : X => f x u) x0 := by
      exact h1.comp (f := fun x : X => (x, u)) h2
    exact h3.continuousWithinAt
  have hev_neg : ∀ᶠ x in 𝓝[U] x0, f x um < 0 :=
    (hcont_u um hum).tendsto.eventually (Iio_mem_nhds hneg)
  have hev_pos : ∀ᶠ x in 𝓝[U] x0, 0 < f x up :=
    (hcont_u up hup).tendsto.eventually (Ioi_mem_nhds hpos)
  filter_upwards [hev_neg, hev_pos, self_mem_nhdsWithin] with x hxneg hxpos hxU
  have hxrpos : 0 < r x := hr x hxU
  have hxroot : f x (r x) = 0 := hroot x hxU
  have hlo : um < r x := by
    rw [lt_iff_not_ge]
    intro hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · have h := hmono x hxU hxrpos hum hlt
      rw [hxroot] at h
      have h' : 0 < f x um := h
      linarith
    · rw [heq] at hxroot
      linarith
  have hhi : r x < up := by
    rw [lt_iff_not_ge]
    intro hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · have h := hmono x hxU hup hxrpos hlt
      rw [hxroot] at h
      have h' : f x up < 0 := h
      linarith
    · rw [← heq] at hxroot
      linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> dsimp [um, up] at hlo hhi <;> linarith

/-- The strictly decreasing version of `continuousOn_of_unique_root_mono`, obtained by
negating the equation. -/
theorem continuousOn_of_unique_root_anti {U : Set X} (hU : IsOpen U)
    {f : X → ℝ → ℝ}
    (hf : ContinuousOn (fun z : X × ℝ => f z.1 z.2) (U ×ˢ Set.Ioi 0))
    (hanti : ∀ x ∈ U, StrictAntiOn (f x) (Set.Ioi 0))
    {r : X → ℝ} (hr : ∀ x ∈ U, 0 < r x) (hroot : ∀ x ∈ U, f x (r x) = 0) :
    ContinuousOn r U := by
  have hf' : ContinuousOn (fun z : X × ℝ => -f z.1 z.2) (U ×ˢ Set.Ioi 0) := hf.neg
  have hmono : ∀ x ∈ U, StrictMonoOn (fun u => -f x u) (Set.Ioi 0) := by
    intro x hx u hu v hv huv
    exact neg_lt_neg (hanti x hx hu hv huv)
  have hroot' : ∀ x ∈ U, (fun u => -f x u) (r x) = 0 := by
    intro x hx
    show -f x (r x) = 0
    rw [hroot x hx]
    ring
  exact continuousOn_of_unique_root_mono hU hf' hmono hr hroot'

/-- A choice-free name for the root of an equation with a unique positive root for every
parameter. -/
noncomputable def uniquePositiveRoot (f : X → ℝ → ℝ)
    (hex : ∀ x, ∃! u : ℝ, 0 < u ∧ f x u = 0) : X → ℝ :=
  fun x => Classical.choose (hex x)

theorem uniquePositiveRoot_pos {f : X → ℝ → ℝ}
    {hex : ∀ x, ∃! u : ℝ, 0 < u ∧ f x u = 0} (x : X) :
    0 < uniquePositiveRoot f hex x :=
  (Classical.choose_spec (hex x)).1.1

theorem uniquePositiveRoot_eq {f : X → ℝ → ℝ}
    {hex : ∀ x, ∃! u : ℝ, 0 < u ∧ f x u = 0} (x : X) :
    f x (uniquePositiveRoot f hex x) = 0 :=
  (Classical.choose_spec (hex x)).1.2

theorem uniquePositiveRoot_unique {f : X → ℝ → ℝ}
    {hex : ∀ x, ∃! u : ℝ, 0 < u ∧ f x u = 0} {x : X} {u : ℝ}
    (hu : 0 < u) (hfu : f x u = 0) :
    uniquePositiveRoot f hex x = u :=
  ((Classical.choose_spec (hex x)).2 u ⟨hu, hfu⟩).symm

/-- **Continuity of `uniquePositiveRoot`** from joint continuity and strict monotonicity in the
unknown. -/
theorem continuousOn_uniquePositiveRoot_mono {U : Set X} (hU : IsOpen U)
    {f : X → ℝ → ℝ}
    (hf : ContinuousOn (fun z : X × ℝ => f z.1 z.2) (U ×ˢ Set.Ioi 0))
    (hmono : ∀ x ∈ U, StrictMonoOn (f x) (Set.Ioi 0))
    (hex : ∀ x, ∃! u : ℝ, 0 < u ∧ f x u = 0) :
    ContinuousOn (uniquePositiveRoot f hex) U :=
  continuousOn_of_unique_root_mono hU hf hmono
    (fun x _ => uniquePositiveRoot_pos x)
    (fun x _ => uniquePositiveRoot_eq x)

theorem continuousOn_uniquePositiveRoot_anti {U : Set X} (hU : IsOpen U)
    {f : X → ℝ → ℝ}
    (hf : ContinuousOn (fun z : X × ℝ => f z.1 z.2) (U ×ˢ Set.Ioi 0))
    (hanti : ∀ x ∈ U, StrictAntiOn (f x) (Set.Ioi 0))
    (hex : ∀ x, ∃! u : ℝ, 0 < u ∧ f x u = 0) :
    ContinuousOn (uniquePositiveRoot f hex) U :=
  continuousOn_of_unique_root_anti hU hf hanti
    (fun x _ => uniquePositiveRoot_pos x)
    (fun x _ => uniquePositiveRoot_eq x)

/-- Two positive roots of a strictly monotone equation on the positive reals coincide. -/
theorem unique_root_of_strictMonoOn {f : ℝ → ℝ} {u v : ℝ}
    (hmono : StrictMonoOn f (Set.Ioi 0)) (hu : 0 < u) (hv : 0 < v)
    (hfu : f u = 0) (hfv : f v = 0) : u = v := by
  rcases lt_trichotomy u v with h | h | h
  · have := hmono hu hv h
    linarith
  · exact h
  · have := hmono hv hu h
    linarith

end SafeAgents.OpenHier.ParametricRoot

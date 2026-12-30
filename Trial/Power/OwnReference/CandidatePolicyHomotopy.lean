import Trial.Power.OwnReference.ParLimits
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Order.IntermediateValue

/-!
# Connected strength graphs of candidate policies

A continuous selection of policies indexed by strength has a connected, indeed
path-connected, graph over every connected parameter set.  Monotonicity is not
needed for this topological conclusion.  We specialize the general statement to
the finite Boltzmann policy on a strength ray and identify its zero-strength and
infinite-strength endpoints.
-/

namespace SafeAgents.CandidatePolicyHomotopy

open Filter Set Topology
open SafeAgents.Constrained
open SafeAgents.SoftmaxHomotopy
open scoped Classical

/-- The graph of a policy selection over a set of strengths. -/
def strengthGraph {E : Type*} (π : ℝ → E) (s : Set ℝ) : Set (ℝ × E) :=
  (fun β => (β, π β)) '' s

/-- A continuous policy selection has preconnected graph over a preconnected
set of strengths. -/
theorem isPreconnected_strengthGraph {E : Type*} [TopologicalSpace E]
    {π : ℝ → E} {s : Set ℝ} (hs : IsPreconnected s) (hπ : Continuous π) :
    IsPreconnected (strengthGraph π s) := by
  exact hs.image _ (continuous_id.prodMk hπ).continuousOn

/-- A continuous policy selection has connected graph over a connected set of
strengths. -/
theorem isConnected_strengthGraph {E : Type*} [TopologicalSpace E]
    {π : ℝ → E} {s : Set ℝ} (hs : IsConnected s) (hπ : Continuous π) :
    IsConnected (strengthGraph π s) := by
  exact hs.image _ (continuous_id.prodMk hπ).continuousOn

/-- A continuous policy selection has path-connected graph over a path-connected
set of strengths. -/
theorem isPathConnected_strengthGraph {E : Type*} [TopologicalSpace E]
    {π : ℝ → E} {s : Set ℝ} (hs : IsPathConnected s) (hπ : Continuous π) :
    IsPathConnected (strengthGraph π s) := by
  exact hs.image (continuous_id.prodMk hπ)

/-- The strength projection of a policy graph is exactly its parameter set. -/
theorem fst_strengthGraph {E : Type*} (π : ℝ → E) (s : Set ℝ) :
    Prod.fst '' strengthGraph π s = s := by
  ext β
  constructor
  · rintro ⟨p, ⟨γ, hγ, rfl⟩, rfl⟩
    exact hγ
  · intro hβ
    exact ⟨(β, π β), ⟨β, hβ, rfl⟩, rfl⟩

/-- Over a preconnected parameter set, the graph of a continuous selection is
the whole connected component through any of its points. -/
theorem connectedComponentIn_strengthGraph {E : Type*} [TopologicalSpace E]
    {π : ℝ → E} {s : Set ℝ} (hs : IsPreconnected s) (hπ : Continuous π)
    {β : ℝ} (hβ : β ∈ s) :
    connectedComponentIn (strengthGraph π s) (β, π β) = strengthGraph π s := by
  exact (isPreconnected_strengthGraph hs hπ).connectedComponentIn ⟨β, hβ, rfl⟩

/-- Consequently, the connected component through any point of the graph
projects onto the whole preconnected parameter set. -/
theorem fst_connectedComponentIn_strengthGraph {E : Type*} [TopologicalSpace E]
    {π : ℝ → E} {s : Set ℝ} (hs : IsPreconnected s) (hπ : Continuous π)
    {β : ℝ} (hβ : β ∈ s) :
    Prod.fst '' connectedComponentIn (strengthGraph π s) (β, π β) = s := by
  rw [connectedComponentIn_strengthGraph hs hπ hβ]
  exact fst_strengthGraph π s

/-- The finite Boltzmann policy on the strength ray `β ↦ β • q`, as a whole
function of the action. -/
noncomputable def softmaxPolicy {A : Type} (l : List A) (q : A → ℝ) (β : ℝ) :
    A → ℝ :=
  fun a => (boltz l (fun b => β * q b)).toFinsupp a

/-- The strength graph of the finite Boltzmann policy. -/
noncomputable def softmaxStrengthGraph {A : Type} (l : List A) (q : A → ℝ)
    (s : Set ℝ) : Set (ℝ × (A → ℝ)) :=
  strengthGraph (softmaxPolicy l q) s

/-- The whole finite Boltzmann policy is continuous in its strength. -/
theorem continuous_softmaxPolicy {A : Type} {l : List A} (hl : l ≠ [])
    (hn : l.Nodup) (q : A → ℝ) : Continuous (softmaxPolicy l q) := by
  have hs : Continuous (fun β : ℝ => fun b => β * q b) :=
    continuous_pi fun b => continuous_id.mul continuous_const
  change Continuous (fun β : ℝ => fun a =>
    (boltz l (fun b => β * q b)).toFinsupp a)
  simpa only [Function.comp_def] using
    (continuous_policy (l := l) hl hn).comp hs

/-- At zero strength the whole policy is uniform on the menu and zero outside
it. -/
theorem softmaxPolicy_zero {A : Type} {l : List A} (hn : l.Nodup) (q : A → ℝ) :
    softmaxPolicy l q 0 =
      fun a => if a ∈ l then 1 / (l.length : ℝ) else 0 := by
  classical
  funext a
  by_cases ha : a ∈ l
  · simp only [softmaxPolicy, ite_eq_left ha]
    exact apply_zero hn q ha
  · simp only [softmaxPolicy, ite_eq_right ha]
    exact boltz_apply_out _ ha

/-- At infinite strength, a strict maximiser attracts the whole policy: the
limit in the product topology is the point mass at that maximiser. -/
theorem tendsto_softmaxPolicy_atTop_of_strict {A : Type} {l : List A}
    (hn : l.Nodup) (q : A → ℝ) {a₀ : A} (ha₀ : a₀ ∈ l)
    (hstrict : ∀ b ∈ l, b ≠ a₀ → q b < q a₀) :
    Tendsto (softmaxPolicy l q) atTop
      (𝓝 (fun a => if a = a₀ then 1 else 0)) := by
  classical
  rw [tendsto_pi_nhds]
  intro a
  by_cases ha : a = a₀
  · subst a
    simp only
    have h := SafeAgents.Constrained.ParHomotopy.tendsto_boltz_affine_atTop_of_strict
      (l := l) hn q (fun _ => 0) ha₀ hstrict
    simpa [softmaxPolicy] using h
  · have hmax : ∀ b ∈ l, q b ≤ q a₀ := by
      intro b hb
      by_cases hba : b = a₀
      · subst b
        exact le_rfl
      · exact (hstrict b hb hba).le
    have h := SafeAgents.Constrained.ParHomotopy.tendsto_boltz_affine_atTop
      (l := l) hn q (fun _ => 0) ha₀ hmax a
    have hnot : a ∉ l.filter (fun b => q b = q a₀) := by
      intro hmem
      rw [List.mem_filter] at hmem
      have hlt : q a < q a₀ := hstrict a hmem.1 ha
      have heq : q a = q a₀ := by simpa using hmem.2
      linarith
    rw [boltz_apply_out _ hnot] at h
    simpa [softmaxPolicy, ha] using h

/-- The nonnegative-strength graph of the finite Boltzmann policy is connected. -/
theorem isConnected_softmaxStrengthGraph_Ici {A : Type} {l : List A}
    (hl : l ≠ []) (hn : l.Nodup) (q : A → ℝ) :
    IsConnected (softmaxStrengthGraph l q (Ici 0)) := by
  simpa only [softmaxStrengthGraph] using
    isConnected_strengthGraph isConnected_Ici (continuous_softmaxPolicy hl hn q)

/-- The nonnegative-strength graph of the finite Boltzmann policy is path
connected, so any two candidate policies on the ray are joined within the graph. -/
theorem isPathConnected_softmaxStrengthGraph_Ici {A : Type} {l : List A}
    (hl : l ≠ []) (hn : l.Nodup) (q : A → ℝ) :
    IsPathConnected (softmaxStrengthGraph l q (Ici 0)) := by
  simpa only [softmaxStrengthGraph] using
    isPathConnected_strengthGraph
      ((convex_Ici (0 : ℝ)).isPathConnected nonempty_Ici)
      (continuous_softmaxPolicy hl hn q)

/-- The connected component through the zero-strength policy meets every
nonnegative strength, and its strength projection is exactly `Ici 0`. -/
theorem fst_connectedComponentIn_softmaxStrengthGraph_Ici {A : Type} {l : List A}
    (hl : l ≠ []) (hn : l.Nodup) (q : A → ℝ) :
    Prod.fst '' connectedComponentIn (softmaxStrengthGraph l q (Ici 0))
      (0, softmaxPolicy l q 0) = Ici 0 := by
  simpa only [softmaxStrengthGraph] using
    (fst_connectedComponentIn_strengthGraph
      (π := softmaxPolicy l q) (s := Ici (0 : ℝ)) isPreconnected_Ici
      (continuous_softmaxPolicy hl hn q) (show (0 : ℝ) ∈ Ici 0 from mem_Ici.2 le_rfl))

end SafeAgents.CandidatePolicyHomotopy

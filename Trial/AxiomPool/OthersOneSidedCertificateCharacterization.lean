import Trial.AxiomPool.OthersUniformPotential
import Trial.AxiomPool.OthersReachablePathPotential

/-!
# One-sided global mean-payoff certificates at a threshold

For a finite arena and a real mean `μ`, a global Max lower certificate exists
exactly when every state's max-min value is at least `μ`; dually a global Min
upper certificate exists exactly when every state's max-min value is at most
`μ`.  The constructions use the uniform memoryless optimal pair and the
canonical infimum and supremum path potentials.
-/

namespace SafeAgents.Others.OneSidedCertificateCharacterization

open Filter
open scoped Topology

open SafeAgents.Others.MeanPayoff
open SafeAgents.Others.PotentialMeanPayoff
open SafeAgents.Others.MemorylessMeanPayoff
open SafeAgents.Others.MemorylessProfileEnergy (MaxValid MinValid)
open SafeAgents.Others.HistoryEnergy
open SafeAgents.Others.PathPotential
open SafeAgents.Others.ClosedWalkOptimality
open SafeAgents.Others.ReachablePathPotential
open SafeAgents.Others.UniformPotential

variable {S A : Type*} [Fintype S] [Fintype A]

/-- A global Max lower certificate at `μ` implies every state's max-min value
is at least `μ`. -/
theorem le_maxMinValue_of_maxLowerCertificate (G : Arena S A) (μ : ℝ)
    {V : S → ℝ} {σ : Strategy G} (hσ : MaxLowerCertificate G μ V σ) (s : S) :
    μ ≤ maxMinValue G s := by
  classical
  have hσf : MaxValid G σ.choose := fun x _ => σ.valid x
  have hlow : ∀ τ' : S → A, MinValid G τ' →
      μ ≤ profileValue G σ.choose τ' s := by
    intro τ' hτ'
    let p : Play G s := profilePlay G σ.choose τ' hσf hτ' s
    have hp : FollowsMax G p σ := by
      intro n hn
      have hn' : G.owner
          (MemorylessProfileEnergy.play G σ.choose τ' s n) = .max := hn
      change MemorylessProfileEnergy.action G σ.choose τ'
        (MemorylessProfileEnergy.play G σ.choose τ' s n) =
          σ.choose (MemorylessProfileEnergy.play G σ.choose τ' s n)
      simp [MemorylessProfileEnergy.action, hn']
    have hge := liminf_cesaro_ge_of_maxCertificate p hσ hp
    have hces : (fun n => p.cesaro n) = profileCesaro G σ.choose τ' s := by
      funext n
      exact profilePlay_cesaro G σ.choose τ' hσf hτ' s n
    have hlim : liminf (fun n => p.cesaro n) atTop =
        profileValue G σ.choose τ' s := by
      rw [hces]
      exact (tendsto_profileCesaro G σ.choose τ' s).liminf_eq
    rwa [hlim] at hge
  have hinf : μ ≤ (minStrategies G).inf' (minStrategies_nonempty G s)
      (fun τ' => profileValue G σ.choose τ' s) := by
    apply Finset.le_inf'
    intro τ' hτ'
    exact hlow τ' (mem_minStrategies.mp hτ')
  exact hinf.trans (Finset.le_sup' (s := maxStrategies G)
    (f := fun σ' => (minStrategies G).inf' (minStrategies_nonempty G s)
      (fun τ' => profileValue G σ' τ' s))
    (mem_maxStrategies.mpr hσf))

/-- Every threshold not above the pointwise max-min values admits a global Max
lower certificate. -/
theorem exists_maxLowerCertificate_of_le_maxMinValue (G : Arena S A) (μ : ℝ)
    (hμ : ∀ s, μ ≤ maxMinValue G s) :
    ∃ (V : S → ℝ) (σ : Strategy G), MaxLowerCertificate G μ V σ := by
  classical
  obtain ⟨σ, τ, hσvalid, hτvalid, hopt⟩ := exists_uniformMemorylessOptimal G
  have hlow : ∀ s (τ' : S → A), MinValid G τ' →
      μ ≤ profileValue G σ τ' s := by
    intro s τ' hτ'
    exact le_trans (hμ s) ((hopt s).1 τ' hτ')
  have hclosed : ∀ s,
      AllReachableClosedWalksNonNeg (shiftArena G μ) σ s := fun s =>
    m8allReachableClosedWalksNonNeg_shift_of_le_profileValue
      G μ σ hσvalid s (hlow s)
  exact ⟨lowerPotential G μ σ, maxStrategy G σ hσvalid,
    maxLowerCertificate_of_closedWalks G μ σ hσvalid hclosed⟩

/-- **Global Max lower certificates are exactly the thresholds below the
pointwise max-min value.** -/
theorem exists_maxLowerCertificate_iff_le_maxMinValue
    (G : Arena S A) (μ : ℝ) :
    (∃ (V : S → ℝ) (σ : Strategy G), MaxLowerCertificate G μ V σ) ↔
      ∀ s, μ ≤ maxMinValue G s := by
  constructor
  · rintro ⟨V, σ, hσ⟩ s
    exact le_maxMinValue_of_maxLowerCertificate G μ hσ s
  · exact exists_maxLowerCertificate_of_le_maxMinValue G μ

/-- A global Min upper certificate at `μ` implies every state's max-min value
is at most `μ`. -/
theorem maxMinValue_le_of_minUpperCertificate (G : Arena S A) (μ : ℝ)
    {W : S → ℝ} {τ : Strategy G} (hτ : MinUpperCertificate G μ W τ) (s : S) :
    maxMinValue G s ≤ μ := by
  classical
  have hτf : MinValid G τ.choose := fun x _ => τ.valid x
  have hupp : ∀ σ' : S → A, MaxValid G σ' →
      profileValue G σ' τ.choose s ≤ μ := by
    intro σ' hσ'
    let p : Play G s := profilePlay G σ' τ.choose hσ' hτf s
    have hp : FollowsMin G p τ := by
      intro n hn
      have hn' : G.owner
          (MemorylessProfileEnergy.play G σ' τ.choose s n) = .min := hn
      change MemorylessProfileEnergy.action G σ' τ.choose
        (MemorylessProfileEnergy.play G σ' τ.choose s n) =
          τ.choose (MemorylessProfileEnergy.play G σ' τ.choose s n)
      simp [MemorylessProfileEnergy.action, hn']
    have hle := limsup_cesaro_le_of_minCertificate p hτ hp
    have hces : (fun n => p.cesaro n) = profileCesaro G σ' τ.choose s := by
      funext n
      exact profilePlay_cesaro G σ' τ.choose hσ' hτf s n
    have hlim : limsup (fun n => p.cesaro n) atTop =
        profileValue G σ' τ.choose s := by
      rw [hces]
      exact (tendsto_profileCesaro G σ' τ.choose s).limsup_eq
    rwa [hlim] at hle
  unfold maxMinValue
  apply Finset.sup'_le
  intro σ' hσ'
  calc
    (minStrategies G).inf' (minStrategies_nonempty G s)
        (fun τ' => profileValue G σ' τ' s)
        ≤ profileValue G σ' τ.choose s :=
      Finset.inf'_le _ (mem_minStrategies.mpr hτf)
    _ ≤ μ := hupp σ' (mem_maxStrategies.mp hσ')

/-- Every threshold not below the pointwise max-min values admits a global Min
upper certificate. -/
theorem exists_minUpperCertificate_of_maxMinValue_le (G : Arena S A) (μ : ℝ)
    (hμ : ∀ s, maxMinValue G s ≤ μ) :
    ∃ (W : S → ℝ) (τ : Strategy G), MinUpperCertificate G μ W τ := by
  classical
  obtain ⟨σ, τ, hσvalid, hτvalid, hopt⟩ := exists_uniformMemorylessOptimal G
  have hupp : ∀ s (σ' : S → A), MaxValid G σ' →
      profileValue G σ' τ s ≤ μ := by
    intro s σ' hσ'
    exact le_trans ((hopt s).2 σ' hσ') (hμ s)
  have hclosed : ∀ s,
      AllReachableClosedWalksNonNeg
        (negArena (shiftArena (swapArena G) μ)) τ s := fun s =>
    allReachableClosedWalksNonNeg_negShiftSwap_of_profileValue_le
      G τ hτvalid s μ (hupp s)
  exact ⟨fun s => upperPotential (swapArena G) μ τ s,
    minStrategy G τ hτvalid,
    minUpperCertificate_of_closedWalks G μ τ hτvalid hclosed⟩

/-- **Global Min upper certificates are exactly the thresholds above the
pointwise max-min value.** -/
theorem exists_minUpperCertificate_iff_maxMinValue_le
    (G : Arena S A) (μ : ℝ) :
    (∃ (W : S → ℝ) (τ : Strategy G), MinUpperCertificate G μ W τ) ↔
      ∀ s, maxMinValue G s ≤ μ := by
  constructor
  · rintro ⟨W, τ, hτ⟩ s
    exact maxMinValue_le_of_minUpperCertificate G μ hτ s
  · exact exists_minUpperCertificate_of_maxMinValue_le G μ

end SafeAgents.Others.OneSidedCertificateCharacterization

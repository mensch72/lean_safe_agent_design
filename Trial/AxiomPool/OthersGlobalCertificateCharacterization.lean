import Trial.AxiomPool.OthersUniformPotential
import Trial.AxiomPool.OthersPotentialDomainAudit

/-!
# Constant-value arenas are exactly those with matching global certificates

On a finite mean-payoff arena, global lower and upper certificates at the same
mean exist if and only if the max-min value is that constant on every state.
The reverse direction is `exists_global_pathPotential_certificates_of_constant_maxMinValue`;
the forward direction reads the value off the two certificate strategies.
-/

namespace SafeAgents.Others.GlobalCertificateCharacterization

open Filter
open scoped Topology

open SafeAgents.Others.MeanPayoff
open SafeAgents.Others.PotentialMeanPayoff
open SafeAgents.Others.MemorylessMeanPayoff
open SafeAgents.Others.MemorylessProfileEnergy (MaxValid MinValid)
open SafeAgents.Others.PathPotential
open SafeAgents.Others.UniformPotential

variable {S A : Type*} [Fintype S] [Fintype A]

/-- Matching global certificates at `μ` force every start state's finite
max-min value to be `μ`. -/
theorem maxMinValue_eq_of_matching_certificates (G : Arena S A) (μ : ℝ)
    {V W : S → ℝ} {σ τ : Strategy G}
    (hσ : MaxLowerCertificate G μ V σ)
    (hτ : MinUpperCertificate G μ W τ) (s : S) :
    maxMinValue G s = μ := by
  classical
  have hσf : MaxValid G σ.choose := fun x _ => σ.valid x
  have hτf : MinValid G τ.choose := fun x _ => τ.valid x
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
  have hdet : MemorylessDeterminedAt G s μ := by
    constructor
    · refine ⟨σ.choose, mem_maxStrategies.mpr hσf, ?_⟩
      intro τ' hτ'
      exact hlow τ' (mem_minStrategies.mp hτ')
    · refine ⟨τ.choose, mem_minStrategies.mpr hτf, ?_⟩
      intro σ' hσ'
      exact hupp σ' (mem_maxStrategies.mp hσ')
  exact (maxMinValue_eq_minMaxValue_of_determined G s hdet).1

/-- **Exact characterisation.**  A finite arena admits matching global lower
and upper certificates at `μ` exactly when `maxMinValue` is constant `μ` on
all states. -/
theorem exists_matching_certificates_iff_constant_maxMinValue
    (G : Arena S A) (μ : ℝ) :
    (∃ V W : S → ℝ, ∃ σ τ : Strategy G,
      MaxLowerCertificate G μ V σ ∧ MinUpperCertificate G μ W τ) ↔
      ∀ s, maxMinValue G s = μ := by
  constructor
  · rintro ⟨V, W, σ, τ, hσ, hτ⟩ s
    exact maxMinValue_eq_of_matching_certificates G μ hσ hτ s
  · intro hμ
    obtain ⟨σ, τ, hσ, hτ, hcert, hcertM⟩ :=
      exists_global_pathPotential_certificates_of_constant_maxMinValue G μ hμ
    exact ⟨lowerPotential G μ σ,
      fun s => upperPotential (swapArena G) μ τ s,
      maxStrategy G σ hσ, minStrategy G τ hτ, hcert, hcertM⟩

/-- When two states have different finite max-min values, no single mean
admits matching global certificates. -/
theorem not_exists_matching_certificates_of_value_ne
    (G : Arena S A) {s t : S} (hst : maxMinValue G s ≠ maxMinValue G t) :
    ¬ ∃ (μ : ℝ) (V W : S → ℝ) (σ τ : Strategy G),
      MaxLowerCertificate G μ V σ ∧ MinUpperCertificate G μ W τ := by
  rintro ⟨μ, V, W, σ, τ, hσ, hτ⟩
  apply hst
  rw [maxMinValue_eq_of_matching_certificates G μ hσ hτ s,
    maxMinValue_eq_of_matching_certificates G μ hσ hτ t]

end SafeAgents.Others.GlobalCertificateCharacterization

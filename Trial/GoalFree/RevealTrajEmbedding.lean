import Trial.Power.TrajCountGoalAxioms
import RevealingGoals.Capability

/-!
# Embedding RevealingGoals goals into the HumanModel trajectory count

If the goals of a finite RevealingGoals game inject into the trajectory goals of a
`HumanModel`, with the same capabilities, then their power sum is at most
`HumanModel.trajCount`.  The additional trajectory goals only add nonnegative terms.
-/

noncomputable section

open scoped Classical

namespace SafeAgents

namespace GoalFree

/-- The sum over an injected finite family of goals is at most the integral over the whole
goal family, provided all contributions are nonnegative. -/
theorem GoalFamily.HasIntegral.sum_embedding_le
    {Γ A M ι : Type} [Fintype ι] {𝒢 : GoalFamily Γ A M}
    {f : Γ → ℝ} {v : ℝ} (hInt : 𝒢.HasIntegral f v)
    (e : ι → Γ) (he : Function.Injective e)
    (heMem : ∀ i, 𝒢.carrier (e i))
    (hf : ∀ g, 𝒢.carrier g → 0 ≤ f g) :
    ∑ i, f (e i) ≤ v := by
  classical
  obtain ⟨l, hlNodup, hlMem, hlSupp, hlSum⟩ := hInt
  let T : Finset Γ := l.toFinset ∪ Finset.univ.image e
  have hInt' : 𝒢.HasIntegral f v := ⟨l, hlNodup, hlMem, hlSupp, hlSum⟩
  have hTmem : ∀ g ∈ T, 𝒢.carrier g := by
    intro g hg
    rw [Finset.mem_union] at hg
    rcases hg with hg | hg
    · exact hlMem g (List.mem_toFinset.1 hg)
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hg
      exact heMem i
  have hTsupport : ∀ g, 𝒢.carrier g → f g ≠ 0 → g ∈ T := by
    intro g hg hfne
    exact Finset.mem_union_left _ (List.mem_toFinset.2 (hlSupp g hg hfne))
  have hsumT : ∑ g ∈ T, f g = v :=
    GoalFamily.HasIntegral.sum_eq hInt' hTmem hTsupport
  have hsub : Finset.univ.image e ⊆ T := Finset.subset_union_right
  have hle : ∑ g ∈ Finset.univ.image e, f g ≤ ∑ g ∈ T, f g :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun g hg _ => hf g (hTmem g hg)
  have himage : ∑ g ∈ Finset.univ.image e, f g = ∑ i, f (e i) := by
    apply Finset.sum_image
    intro i _ j _ hij
    exact he hij
  rw [himage, hsumT] at hle
  exact hle

/-- The injected sum is strictly below the integral when a carrier goal outside the injected
range has a positive contribution. -/
theorem GoalFamily.HasIntegral.sum_embedding_lt
    {Γ A M ι : Type} [Fintype ι] {𝒢 : GoalFamily Γ A M}
    {f : Γ → ℝ} {v : ℝ} (hInt : 𝒢.HasIntegral f v)
    (e : ι → Γ) (he : Function.Injective e)
    (heMem : ∀ i, 𝒢.carrier (e i))
    (hf : ∀ g, 𝒢.carrier g → 0 ≤ f g)
    {g₀ : Γ} (hg₀Mem : 𝒢.carrier g₀) (hg₀ : ∀ i, e i ≠ g₀) (hfpos : 0 < f g₀) :
    ∑ i, f (e i) < v := by
  classical
  obtain ⟨l, hlNodup, hlMem, hlSupp, hlSum⟩ := hInt
  let T : Finset Γ := l.toFinset ∪ Finset.univ.image e
  have hInt' : 𝒢.HasIntegral f v := ⟨l, hlNodup, hlMem, hlSupp, hlSum⟩
  have hTmem : ∀ g ∈ T, 𝒢.carrier g := by
    intro g hg
    rw [Finset.mem_union] at hg
    rcases hg with hg | hg
    · exact hlMem g (List.mem_toFinset.1 hg)
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hg
      exact heMem i
  have hTsupport : ∀ g, 𝒢.carrier g → f g ≠ 0 → g ∈ T := by
    intro g hg hfne
    exact Finset.mem_union_left _ (List.mem_toFinset.2 (hlSupp g hg hfne))
  have hsumT : ∑ g ∈ T, f g = v :=
    GoalFamily.HasIntegral.sum_eq hInt' hTmem hTsupport
  have hsub : Finset.univ.image e ⊆ T := Finset.subset_union_right
  have hg₀T : g₀ ∈ T := hTsupport g₀ hg₀Mem hfpos.ne'
  have hg₀image : g₀ ∉ Finset.univ.image e := by
    intro hg
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hg
    exact hg₀ i hi
  have hlt : ∑ g ∈ Finset.univ.image e, f g < ∑ g ∈ T, f g :=
    Finset.sum_lt_sum_of_subset hsub hg₀T hg₀image hfpos
      (fun g hg _ => hf g (hTmem g hg))
  have himage : ∑ g ∈ Finset.univ.image e, f g = ∑ i, f (e i) := by
    apply Finset.sum_image
    intro i _ j _ hij
    exact he hij
  rw [himage, hsumT] at hlt
  exact hlt

section HumanModelEmbedding

variable {S : GameSig} {X : Type} [DecidableEq X]
variable (H : HumanModel S (GoalSet (List X) X X ℝ) X X ℝ)
variable (W : WorldModel S X ℝ) (w : Move S X → ℝ) (π : Profile S ℝ) (h : S.M)
variable {p₀ ζ : ℝ} (hp₀ : 0 < p₀) (hζ : 0 < ζ)
variable (hW : W.toEventGameForm.WF)
variable (hw : ∀ m, W.toEventGameForm.IsMove m → 0 ≤ w m)
variable (hσ : ∀ a, (H.aimed W.toEventGameForm π h a).IsPolicyAtDraws W.toEventGameForm)
variable (hH : H.goals h = GoalSet.trajectory W (fun s y => decide (y = s)) p₀)
variable (hU : (GoalSet.trajectory W (fun s y => decide (y = s)) p₀).Unweighted)
variable (x : X)

include hp₀ hζ hW hw hσ hH hU

/-- An injected family of capabilities has power sum at most `HumanModel.trajCount` when its
goals embed into the trajectory carrier and its capabilities agree with the HumanModel ones. -/
theorem HumanModel.sum_capability_pow_le_trajCount_of_embedding
    {ι : Type} [Fintype ι] (c : ι → ℝ) (e : ι → List X)
    (he : Function.Injective e)
    (heMem : ∀ i, (GoalSet.trajectory W (fun s y => decide (y = s)) p₀).carrier (e i))
    (hcap : ∀ i, H.cap W.toEventGameForm w π h (fun _ _ => 0) (e i) x = c i)
    (hnonneg : ∀ l, (GoalSet.trajectory W (fun s y => decide (y = s)) p₀).carrier l →
      0 ≤ H.cap W.toEventGameForm w π h (fun _ _ => 0) l x) :
    ∑ i, c i ^ ζ ≤ H.trajCount W w π h (goalContributionReal ζ) p₀ x := by
  have h := GoalFamily.HasIntegral.sum_embedding_le
    (H.trajCount_hasIntegral_real_unweighted W w π h hp₀ hζ hW hw hσ hH hU x)
    e he heMem (fun l hl => Real.rpow_nonneg (hnonneg l hl) ζ)
  simpa only [hcap] using h

/-- The RevealingGoals individual power of an embedded capability profile is at most the
base-two logarithm of `HumanModel.trajCount`. -/
theorem HumanModel.indPower_le_logb_trajCount_of_embedding
    {ι : Type} [Fintype ι] (c : ι → ℝ) (e : ι → List X)
    (he : Function.Injective e)
    (heMem : ∀ i, (GoalSet.trajectory W (fun s y => decide (y = s)) p₀).carrier (e i))
    (hcap : ∀ i, H.cap W.toEventGameForm w π h (fun _ _ => 0) (e i) x = c i)
    (hnonneg : ∀ l, (GoalSet.trajectory W (fun s y => decide (y = s)) p₀).carrier l →
      0 ≤ H.cap W.toEventGameForm w π h (fun _ _ => 0) l x)
    (hpos : 0 < ∑ i, c i ^ ζ) :
    RevealingGoals.indPower ζ c ≤
      Real.logb 2 (H.trajCount W w π h (goalContributionReal ζ) p₀ x) := by
  exact Real.logb_le_logb_of_le one_lt_two hpos
    (HumanModel.sum_capability_pow_le_trajCount_of_embedding H W w π h hp₀ hζ hW hw hσ hH hU x
      c e he heMem hcap hnonneg)

/-- **Comparison with a RevealingGoals game.**  If its goals inject into the HumanModel
trajectory goals and the two capability notions agree on the embedded goals, its individual
power is at most `log₂` of the HumanModel trajectory count. -/
theorem HumanModel.revealingIndPower_le_logb_trajCount_of_embedding
    {R Ah ι : Type} [Fintype R] [Fintype Ah] [Fintype ι] {T : ℕ}
    (G : RevealingGoals.Game R Ah ι T)
    (sat : ι → Finset (Fin (T + 1) → R)) (γ : ℝ) (e : ι → List X)
    (he : Function.Injective e)
    (heMem : ∀ i, (GoalSet.trajectory W (fun s y => decide (y = s)) p₀).carrier (e i))
    (hcap : ∀ i, H.cap W.toEventGameForm w π h (fun _ _ => 0) (e i) x =
      G.capability sat γ i)
    (hnonneg : ∀ l, (GoalSet.trajectory W (fun s y => decide (y = s)) p₀).carrier l →
      0 ≤ H.cap W.toEventGameForm w π h (fun _ _ => 0) l x)
    (hpos : 0 < ∑ i, (G.capability sat γ i) ^ ζ) :
    RevealingGoals.indPower ζ (G.capability sat γ) ≤
      Real.logb 2 (H.trajCount W w π h (goalContributionReal ζ) p₀ x) := by
  exact HumanModel.indPower_le_logb_trajCount_of_embedding H W w π h hp₀ hζ hW hw hσ hH hU x
    (G.capability sat γ) e he heMem hcap hnonneg hpos

end HumanModelEmbedding

end GoalFree

end SafeAgents

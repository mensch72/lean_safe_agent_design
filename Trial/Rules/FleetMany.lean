import Trial.Rules.RoughCommonShock
import Trial.Rules.RoughDependency
import Trial.Rules.RoughOverlappingShocks
import Trial.Rules.HierTeamArranged
import Trial.Rules.HierDamage
/-!
# Many people harmed at once
Sharp finite-law victim bounds, independent groups, sharing, and a Team whole-play corollary.
-/
namespace SafeAgents.Events.FleetMany
open SafeAgents SafeAgents.Constrained Finset
open SafeAgents.Events.BoundedDifferencesSharpness
open SafeAgents.Constrained.TeamRule (together)
noncomputable section
variable {Ω ι : Type} [Fintype ι] [DecidableEq ι]
-- `chance μ E` is the probability of event `E` under the finite law `μ`.
def chance (μ : Meas ℝ Ω) (E : Ω → Prop) : ℝ :=
  letI := Classical.decPred E
  Meas.expect μ fun ω => if E ω then 1 else 0
theorem chance_eq_expect_ite (μ : Meas ℝ Ω) (E : Ω → Prop) [DecidablePred E] : chance μ E = Meas.expect μ fun ω => if E ω then 1 else 0 := by
  unfold chance; apply Meas.expect_congr; intro ω _
  exact ite_congr (s := Classical.decPred E ω) rfl (fun _ => rfl) (fun _ => rfl)
-- `victims v ω` counts the persons marked as victims in outcome `ω`.
def victims (v : Ω → ι → Bool) (ω : Ω) : ℕ := (Finset.univ.filter fun i => v ω i = true).card
-- `meanVictims μ v` is the expected number of victims.
def meanVictims (μ : Meas ℝ Ω) (v : Ω → ι → Bool) : ℝ := Meas.expect μ fun ω => (victims v ω : ℝ)
theorem chance_nonneg {μ : Meas ℝ Ω} (hμ : Meas.IsProb μ) (E : Ω → Prop) : 0 ≤ chance μ E := by
  apply Meas.expect_nonneg hμ.1; intro ω _; split_ifs <;> norm_num
theorem chance_le_one {μ : Meas ℝ Ω} (hμ : Meas.IsProb μ) (E : Ω → Prop) : chance μ E ≤ 1 := by
  calc
    chance μ E ≤ Meas.expect μ (fun _ => (1 : ℝ)) := by
      apply Meas.expect_mono hμ.1; intro ω _; split_ifs <;> norm_num
    _ = 1 := by rw [compound_expect_const, hμ.2, mul_one]
theorem chance_congr {μ : Meas ℝ Ω} {E F : Ω → Prop} (h : ∀ ω, E ω ↔ F ω) : chance μ E = chance μ F := by
  apply Meas.expect_congr; intro ω _; by_cases hE : E ω
  · have hF : F ω := (h ω).1 hE; simp [hE, hF]
  · have hF : ¬F ω := fun hF => hE ((h ω).2 hF); simp [hE, hF]
theorem chance_mono {μ : Meas ℝ Ω} (hμ : Meas.IsProb μ) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) : chance μ E ≤ chance μ F := by
  apply Meas.expect_mono hμ.1; intro ω _; by_cases hE : E ω
  · simp [hE, h ω hE]
  · by_cases hF : F ω <;> simp [hE, hF]
theorem mul_chance_tail_le_expect {μ : Meas ℝ Ω} (hμ : Meas.IsProb μ) (X : Ω → ℕ) (k : ℕ) : (k : ℝ) * chance μ (fun ω => k ≤ X ω) ≤ Meas.expect μ (fun ω => (X ω : ℝ)) := by
  rw [chance, ← SafeAgents.expect_mul_left]; apply Meas.expect_mono hμ.1; intro ω _; by_cases h : k ≤ X ω
  · simpa [h] using (Nat.cast_le.2 h : (k : ℝ) ≤ (X ω : ℝ))
  · simp [h, Nat.cast_nonneg]
theorem chance_tail_le_expect_div {μ : Meas ℝ Ω} (hμ : Meas.IsProb μ) (X : Ω → ℕ) {k : ℕ} (hk : 0 < k) : chance μ (fun ω => k ≤ X ω) ≤ Meas.expect μ (fun ω => (X ω : ℝ)) / k := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  rw [le_div_iff₀ hkR, mul_comm]; exact mul_chance_tail_le_expect hμ X k
theorem meanVictims_eq_sum (μ : Meas ℝ Ω) (v : Ω → ι → Bool) : meanVictims μ v = ∑ i, chance μ (fun ω => v ω i = true) := by
  classical
  have hpoint : ∀ ω, (victims v ω : ℝ) = ∑ i, if v ω i = true then (1 : ℝ) else 0 := by
    intro ω; unfold victims; rw [Finset.card_filter]; push_cast; rfl
  rw [meanVictims, Meas.expect_congr (fun ω _ => hpoint ω)]; simpa only [chance_eq_expect_ite] using SafeAgents.Events.Dependency.expect_sum μ Finset.univ (fun i ω => if v ω i = true then (1 : ℝ) else 0)
theorem chance_exists_le_sum {μ : Meas ℝ Ω} (hμ : Meas.IsProb μ) (E : ι → Ω → Prop) : chance μ (fun ω => ∃ i, E i ω) ≤ ∑ i, chance μ (E i) := by
  classical
  calc
    chance μ (fun ω => ∃ i, E i ω) ≤ Meas.expect μ (fun ω => ∑ i, if E i ω then (1 : ℝ) else 0) := by
      apply Meas.expect_mono hμ.1; intro ω _; by_cases h : ∃ i, E i ω
      · rw [ite_eq_left h]; obtain ⟨i, hi⟩ := h
        have hs := Finset.single_le_sum (s := (Finset.univ : Finset ι)) (f := fun j => if E j ω then (1 : ℝ) else 0)
          (fun j _ => by split_ifs <;> positivity) (Finset.mem_univ i)
        rw [ite_eq_left hi] at hs; exact hs
      · rw [ite_eq_right h]; have hz : ∀ i, ¬E i ω := fun i hi => h ⟨i, hi⟩
        simp only [hz, ite_false, Finset.sum_const_zero]; exact le_rfl
    _ = ∑ i, Meas.expect μ (fun ω => if E i ω then (1 : ℝ) else 0) := SafeAgents.Events.Dependency.expect_sum μ Finset.univ _
    _ = ∑ i, chance μ (E i) := by rfl
theorem victims_le_card (v : Ω → ι → Bool) (ω : Ω) : victims v ω ≤ Fintype.card ι := by
  simpa [victims] using (Finset.card_filter_le (s := (Finset.univ : Finset ι)) (p := fun i => v ω i = true))
theorem meanVictims_le_card_mul_somebody {μ : Meas ℝ Ω} (hμ : Meas.IsProb μ) (v : Ω → ι → Bool) : meanVictims μ v ≤ (Fintype.card ι : ℝ) * chance μ (fun ω => 1 ≤ victims v ω) := by
  rw [meanVictims, chance, ← SafeAgents.expect_mul_left]; apply Meas.expect_mono hμ.1; intro ω _; by_cases h : 1 ≤ victims v ω
  · have hv := victims_le_card v ω; simp only [h, if_true, mul_one]; exact_mod_cast hv
  · have hz : victims v ω = 0 := by omega
    simp [h, hz]
theorem one_le_victims_iff (v : Ω → ι → Bool) (ω : Ω) : 1 ≤ victims v ω ↔ ∃ i, v ω i = true := by
  classical
  change 0 < (Finset.univ.filter fun i => v ω i = true).card ↔ _; rw [Finset.card_pos]
  constructor
  · rintro ⟨i, hi⟩; exact ⟨i, (Finset.mem_filter.1 hi).2⟩
  · rintro ⟨i, hi⟩; exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
theorem bounds_of_each_person {μ : Meas ℝ Ω} (hμ : Meas.IsProb μ) (v : Ω → ι → Bool) {δ : ℝ} {k : ℕ} (hk : 0 < k) (hδ : ∀ i, chance μ (fun ω => v ω i = true) ≤ δ) : meanVictims μ v ≤ (Fintype.card ι : ℝ) * δ ∧ chance μ (fun ω => 1 ≤ victims v ω) ≤ min 1 ((Fintype.card ι : ℝ) * δ) ∧ chance μ (fun ω => k ≤ victims v ω) ≤ min 1 ((Fintype.card ι : ℝ) * δ / k) := by
  have hsum : (∑ i, chance μ (fun ω => v ω i = true)) ≤ (Fintype.card ι : ℝ) * δ := by
    calc
      _ ≤ ∑ _i : ι, δ := Finset.sum_le_sum fun i _ => hδ i
      _ = _ := by simp [nsmul_eq_mul]
  have hmean : meanVictims μ v ≤ (Fintype.card ι : ℝ) * δ := by
    rw [meanVictims_eq_sum]; exact hsum
  have hsome : chance μ (fun ω => 1 ≤ victims v ω) ≤ (Fintype.card ι : ℝ) * δ := by
    calc
      chance μ (fun ω => 1 ≤ victims v ω) = chance μ (fun ω => ∃ i, v ω i = true) := chance_congr (fun ω => one_le_victims_iff v ω)
      _ ≤ ∑ i, chance μ (fun ω => v ω i = true) := chance_exists_le_sum hμ (fun i ω => v ω i = true)
      _ ≤ _ := hsum
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have htail : chance μ (fun ω => k ≤ victims v ω) ≤ (Fintype.card ι : ℝ) * δ / k := by
    refine (chance_tail_le_expect_div hμ (victims v) hk).trans ?_; exact (div_le_div_iff_of_pos_right hkR).2 hmean
  exact ⟨hmean, le_min (chance_le_one hμ _) hsome, le_min (chance_le_one hμ _) htail⟩
theorem bounds_of_somebody {μ : Meas ℝ Ω} (hμ : Meas.IsProb μ) (v : Ω → ι → Bool) {δ : ℝ} {k : ℕ} (hk : 0 < k) (hδ : chance μ (fun ω => 1 ≤ victims v ω) ≤ δ) : meanVictims μ v ≤ (Fintype.card ι : ℝ) * δ ∧ chance μ (fun ω => 1 ≤ victims v ω) ≤ δ ∧ chance μ (fun ω => k ≤ victims v ω) ≤ δ := by
  have hmean : meanVictims μ v ≤ (Fintype.card ι : ℝ) * δ := (meanVictims_le_card_mul_somebody hμ v).trans
      (mul_le_mul_of_nonneg_left hδ (Nat.cast_nonneg _))
  have htail : chance μ (fun ω => k ≤ victims v ω) ≤ δ := (chance_mono hμ (fun ω h => by omega : ∀ ω, k ≤ victims v ω → 1 ≤ victims v ω)).trans hδ
  exact ⟨hmean, hδ, htail⟩
theorem bounds_of_mean {μ : Meas ℝ Ω} (hμ : Meas.IsProb μ) (v : Ω → ι → Bool) {μ₀ : ℝ} {k : ℕ} (hk : 0 < k) (hmean : meanVictims μ v ≤ μ₀) : meanVictims μ v ≤ μ₀ ∧ chance μ (fun ω => 1 ≤ victims v ω) ≤ min 1 μ₀ ∧ chance μ (fun ω => k ≤ victims v ω) ≤ min 1 (μ₀ / k) := by
  have hsome : chance μ (fun ω => 1 ≤ victims v ω) ≤ μ₀ := by
    have h₀ := chance_tail_le_expect_div hμ (victims v) (k := 1) Nat.zero_lt_one
    have h₁ : chance μ (fun ω => 1 ≤ victims v ω) ≤ meanVictims μ v := by
      simpa [meanVictims] using h₀
    exact h₁.trans hmean
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have htail : chance μ (fun ω => k ≤ victims v ω) ≤ μ₀ / k := by
    refine (chance_tail_le_expect_div hμ (victims v) hk).trans ?_; exact (div_le_div_iff_of_pos_right hkR).2 hmean
  exact ⟨hmean, le_min (chance_le_one hμ _) hsome, le_min (chance_le_one hμ _) htail⟩
theorem bounds_of_tail {μ : Meas ℝ Ω} (hμ : Meas.IsProb μ) (v : Ω → ι → Bool) {δ : ℝ} {k : ℕ} (hk : 2 ≤ k) (hkN : k ≤ Fintype.card ι) (hδ : chance μ (fun ω => k ≤ victims v ω) ≤ δ) : meanVictims μ v ≤ ((k : ℝ) - 1) * (1 - δ) + (Fintype.card ι : ℝ) * δ ∧ chance μ (fun ω => 1 ≤ victims v ω) ≤ 1 ∧ chance μ (fun ω => k ≤ victims v ω) ≤ δ := by
  let E : Ω → Prop := fun ω => k ≤ victims v ω
  let N : ℝ := Fintype.card ι
  let K : ℝ := k
  change chance μ E ≤ δ at hδ
  have hKN : K ≤ N := by
    dsimp [K, N]; exact_mod_cast hkN
  have hpoint : ∀ ω, (victims v ω : ℝ) ≤ (K - 1) + (N - (K - 1)) * (if E ω then 1 else 0) := by
    intro ω; by_cases h : E ω
    · have hv : (victims v ω : ℝ) ≤ (Fintype.card ι : ℝ) := by
        exact_mod_cast victims_le_card v ω
      simp only [h, ite_true, mul_one]; dsimp [K, N]; linarith
    · have hv : victims v ω ≤ k - 1 := by
        have : victims v ω < k := by exact Nat.lt_of_not_ge h
        omega
      simp only [h, ite_false, mul_zero, add_zero]
      have hK : K - 1 = ((k - 1 : ℕ) : ℝ) := by
        dsimp [K]; rw [Nat.cast_sub (show 1 ≤ k by omega)]; norm_num
      rw [hK]; exact_mod_cast hv
  have hformula : Meas.expect μ (fun ω => (K - 1) + (N - (K - 1)) * (if E ω then 1 else 0)) =
      (K - 1) + (N - (K - 1)) * chance μ E := by
    rw [Meas.expect_add_fun, SafeAgents.expect_mul_left, compound_expect_const, hμ.2]; simp only [mul_one, chance_eq_expect_ite]
  have hmean₀ : meanVictims μ v ≤ (K - 1) + (N - (K - 1)) * chance μ E := by
    have h := Meas.expect_mono hμ.1 (fun ω _ => hpoint ω)
    rw [hformula] at h; exact h
  have hcoef : 0 ≤ N - (K - 1) := by linarith
  have hmean : meanVictims μ v ≤ (K - 1) * (1 - δ) + N * δ := by
    refine hmean₀.trans ?_
    calc (K - 1) + (N - (K - 1)) * chance μ E ≤ (K - 1) + (N - (K - 1)) * δ :=
        add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hδ hcoef)
      _ = _ := by ring
  exact ⟨hmean, chance_le_one hμ _, hδ⟩
-- The Boolean law that fails with chance `p` and otherwise does nothing.
def commonLaw (p : ℝ) : Meas ℝ Bool := p • Meas.pure true + (1 - p) • Meas.pure false
-- Under `allVictims`, a Boolean outcome either harms everybody or nobody.
def allVictims (b : Bool) (_ : ι) : Bool := b
theorem commonLaw_isProb {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) : Meas.IsProb (commonLaw p) := by
  constructor
  · intro b; cases b <;> simp [commonLaw, Meas.pure, hp₀, sub_nonneg.2 hp₁]
  · rw [Meas.mass_eq_expect]; simp only [commonLaw, Meas.expect_add, Meas.expect_smul, Meas.expect_pure, smul_eq_mul]; ring
theorem victims_allVictims (b : Bool) : victims (allVictims (ι := ι)) b = if b then Fintype.card ι else 0 := by
  cases b <;> simp [victims, allVictims]
theorem commonLaw_counts {p : ℝ} {k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ Fintype.card ι) : meanVictims (commonLaw p) (allVictims (ι := ι)) = (Fintype.card ι : ℝ) * p ∧ chance (commonLaw p) (fun b => 1 ≤ victims (allVictims (ι := ι)) b) = p ∧ chance (commonLaw p) (fun b => k ≤ victims (allVictims (ι := ι)) b) = p := by
  have hN : 0 < Fintype.card ι := by omega
  have hcount : ∀ b, victims (allVictims (ι := ι)) b = if b then Fintype.card ι else 0 := victims_allVictims
  have hmean : meanVictims (commonLaw p) (allVictims (ι := ι)) = (Fintype.card ι : ℝ) * p := by
    simp [meanVictims, commonLaw, Meas.expect_add, Meas.expect_smul, hcount]; ring
  have hsome : chance (commonLaw p) (fun b => 1 ≤ victims (allVictims (ι := ι)) b) = p := by
    have htrue : 1 ≤ victims (allVictims (ι := ι)) true := by
      rw [hcount]; simp only [ite_true]; exact hN
    have hfalse : ¬1 ≤ victims (allVictims (ι := ι)) false := by simp [hcount]
    simp [chance, commonLaw, Meas.expect_add, Meas.expect_smul, htrue, hfalse]
  have htail : chance (commonLaw p) (fun b => k ≤ victims (allVictims (ι := ι)) b) = p := by
    have htrue : k ≤ victims (allVictims (ι := ι)) true := by simp [hcount, hkN]
    have hfalse : ¬k ≤ victims (allVictims (ι := ι)) false := by
      rw [hcount]; simp only [ite_false, not_le]; exact hk
    simp [chance, commonLaw, Meas.expect_add, Meas.expect_smul, htrue, hfalse]
  exact ⟨hmean, hsome, htail⟩
-- Turn weights on a finite type into a finitely supported law.
def finiteLaw {Ω : Type} [Fintype Ω] (w : Ω → ℝ) : Meas ℝ Ω := Finsupp.onFinset Finset.univ w fun _ _ => Finset.mem_univ _
theorem expect_finiteLaw {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (f : Ω → ℝ) : Meas.expect (finiteLaw w) f = ∑ x, w x * f x := by
  classical
  unfold Meas.expect finiteLaw; rw [Finsupp.sum_onFinset]
  · simp only [smul_eq_mul]
  · intro x _
    simp
theorem finiteLaw_isProb {Ω : Type} [Fintype Ω] {w : Ω → ℝ} (hw₀ : ∀ x, 0 ≤ w x) (hw₁ : ∑ x, w x = 1) : Meas.IsProb (finiteLaw w) := by
  constructor
  · intro x; rw [finiteLaw, Finsupp.onFinset_apply]; exact hw₀ x
  · rw [Meas.mass_eq_expect, expect_finiteLaw]; simpa using hw₁
-- Weights for mutually exclusive singleton victims, with total chance `p`.
def singletonWeight (p : ℝ) : Option ι → ℝ
  | none => 1 - p
  | some _ => p / (Fintype.card ι : ℝ)
-- The finite law of mutually exclusive singleton victims.
def singletonLaw (p : ℝ) : Meas ℝ (Option ι) := finiteLaw (singletonWeight p)
-- The outcome `some i` harms exactly person `i`; `none` harms nobody.
def singletonVictims : Option ι → ι → Bool
  | none, _ => false
  | some j, i => decide (i = j)
theorem victims_singleton (o : Option ι) : victims (singletonVictims (ι := ι)) o = match o with | none => 0 | some _ => 1 := by
  cases o with
  | none => simp [victims, singletonVictims]
  | some j =>
      have hfilter : (Finset.univ.filter fun i : ι => i = j) = {j} := by
        ext i; simp [eq_comm]
      simp [victims, singletonVictims, hfilter]
theorem singletonLaw_isProb {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hN : 0 < Fintype.card ι) : Meas.IsProb (singletonLaw (ι := ι) p) := by
  have hNR : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  apply finiteLaw_isProb
  · intro o; cases o <;> simp [singletonWeight, hp₀, sub_nonneg.2 hp₁, div_nonneg, hN]
  · rw [Fintype.sum_option]; simp only [singletonWeight, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp [hNR]; ring
theorem singletonLaw_counts {p : ℝ} (hN : 0 < Fintype.card ι) (i : ι) {k : ℕ} (hk : 2 ≤ k) : chance (singletonLaw (ι := ι) p) (fun o => (singletonVictims (ι := ι)) o i = true) = p / (Fintype.card ι : ℝ) ∧ meanVictims (singletonLaw (ι := ι) p) (singletonVictims (ι := ι)) = p ∧ chance (singletonLaw (ι := ι) p) (fun o => 1 ≤ victims (singletonVictims (ι := ι)) o) = p ∧ chance (singletonLaw (ι := ι) p) (fun o => k ≤ victims (singletonVictims (ι := ι)) o) = 0 := by
  have hNR : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  have hmarg : chance (singletonLaw (ι := ι) p) (fun o => (singletonVictims (ι := ι)) o i = true) = p / (Fintype.card ι : ℝ) := by
    have he : ∀ o, (singletonVictims (ι := ι)) o i = true ↔ o = some i := by
      intro o; cases o <;> simp [singletonVictims, eq_comm]
    rw [chance_congr he, chance, singletonLaw, expect_finiteLaw, Fintype.sum_option]; simp [singletonWeight]
  have hmean : meanVictims (singletonLaw (ι := ι) p) (singletonVictims (ι := ι)) = p := by
    rw [meanVictims, singletonLaw, expect_finiteLaw, Fintype.sum_option]; simp only [victims_singleton, singletonWeight, Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, zero_add, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hNR]
  have hsome : chance (singletonLaw (ι := ι) p) (fun o => 1 ≤ victims (singletonVictims (ι := ι)) o) = p := by
    rw [chance, singletonLaw, expect_finiteLaw, Fintype.sum_option]; simp only [victims_singleton, singletonWeight, Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, zero_add, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Nat.one_le_iff_ne_zero, Nat.reduceEqDiff, ite_true, ite_false]
    field_simp [hNR]; norm_num
  have htail : chance (singletonLaw (ι := ι) p) (fun o => k ≤ victims (singletonVictims (ι := ι)) o) = 0 := by
    have hzero : ∀ o, (if k ≤ victims (singletonVictims (ι := ι)) o then (1 : ℝ) else 0) = 0 := by
      intro o; cases o <;> simp [victims_singleton] <;> omega
    rw [chance_eq_expect_ite, Meas.expect_congr (fun o _ => hzero o)]; simp [SafeAgents.expect_const]
  exact ⟨hmarg, hmean, hsome, htail⟩
-- The finite type of `k`-element subsets of `Person`.
abbrev KSubsets (Person : Type) [Fintype Person] [DecidableEq Person] (k : ℕ) := ↥((Finset.univ : Finset Person).powersetCard k)
theorem card_kSubsets (Person : Type) [Fintype Person] [DecidableEq Person] (k : ℕ) : Fintype.card (KSubsets Person k) = (Fintype.card Person).choose k := by
  classical
  simp [KSubsets]
-- Uniform weights on `k`-subsets, plus a no-victim outcome, with total chance `p`.
def uniformWeight (Person : Type) [Fintype Person] [DecidableEq Person] (k : ℕ) (p : ℝ) :
    Option (KSubsets Person k) → ℝ
  | none => 1 - p
  | some _ => p / ((Fintype.card Person).choose k : ℝ)
-- The uniform `k`-subset law with total chance `p`.
def uniformLaw (Person : Type) [Fintype Person] [DecidableEq Person] (k : ℕ) (p : ℝ) : Meas ℝ (Option (KSubsets Person k)) := finiteLaw (uniformWeight Person k p)
-- A selected subset harms exactly its members; `none` harms nobody.
def uniformVictims (Person : Type) [Fintype Person] [DecidableEq Person] (k : ℕ) :
    Option (KSubsets Person k) → Person → Bool
  | none, _ => false
  | some S, i => decide (i ∈ S.1)
theorem victims_uniform {Person : Type} [Fintype Person] [DecidableEq Person] {k : ℕ} (o : Option (KSubsets Person k)) : victims (uniformVictims Person k) o = match o with | none => 0 | some _ => k := by
  classical
  cases o with
  | none => simp [victims, uniformVictims]
  | some S =>
      have hfilter : (Finset.univ.filter fun i => i ∈ S.1) = S.1 := by
        ext i
        simp
      have hcard := (Finset.mem_powersetCard.1 S.2).2
      simp [victims, uniformVictims, hfilter, hcard]
theorem uniformLaw_isProb {Person : Type} [Fintype Person] [DecidableEq Person] {k : ℕ} (hkN : k ≤ Fintype.card Person) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) : Meas.IsProb (uniformLaw Person k p) := by
  classical
  have hc : 0 < (Fintype.card Person).choose k := Nat.choose_pos hkN
  have hcR : ((Fintype.card Person).choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hc)
  apply finiteLaw_isProb
  · intro o; cases o <;> simp [uniformWeight, hp₀, sub_nonneg.2 hp₁, div_nonneg, hc]
  · rw [Fintype.sum_option]; simp only [uniformWeight, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, card_kSubsets]; field_simp [hcR]; ring
theorem uniformLaw_counts {Person : Type} [Fintype Person] [DecidableEq Person] {k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ Fintype.card Person) (i : Person) (p : ℝ) : chance (uniformLaw Person k p) (fun o => uniformVictims Person k o i = true) = p * (k : ℝ) / (Fintype.card Person : ℝ) ∧ meanVictims (uniformLaw Person k p) (uniformVictims Person k) = p * (k : ℝ) ∧ chance (uniformLaw Person k p) (fun o => k ≤ victims (uniformVictims Person k) o) = p := by
  classical
  have hN : 0 < Fintype.card Person := by omega
  have hc : 0 < (Fintype.card Person).choose k := Nat.choose_pos hkN
  have hNR : (Fintype.card Person : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  have hcR : ((Fintype.card Person).choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hc)
  have hmean : meanVictims (uniformLaw Person k p) (uniformVictims Person k) = p * (k : ℝ) := by
    rw [meanVictims, uniformLaw, expect_finiteLaw, Fintype.sum_option]; simp only [victims_uniform, uniformWeight, Nat.cast_zero, Nat.cast_one, mul_zero, zero_add, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, card_kSubsets]
    field_simp [hcR]
  have hk0 : ¬k ≤ 0 := by omega
  have htail : chance (uniformLaw Person k p) (fun o => k ≤ victims (uniformVictims Person k) o) = p := by
    rw [chance, uniformLaw, expect_finiteLaw, Fintype.sum_option]; simp only [victims_uniform, uniformWeight, le_refl, ite_true, hk0, ite_false, mul_one, mul_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ, card_kSubsets]
    field_simp [hcR] <;> ring
  have hcard : ((Finset.univ.powersetCard k).filter fun S : Finset Person => i ∈ S).card = ((Fintype.card Person - 1).choose (k - 1)) := by
    have h := Finset.card_filter_powersetCard_subset ({i} : Finset Person) (Finset.univ : Finset Person) k (by simp) (by simp; exact hk)
    simpa [Finset.singleton_subset_iff] using h
  have hchoose := Nat.add_one_mul_choose_eq (Fintype.card Person - 1) (k - 1)
  rw [Nat.sub_add_cancel hN, Nat.sub_add_cancel hk] at hchoose; have hmarg : chance (uniformLaw Person k p) (fun o => uniformVictims Person k o i = true) = p * (k : ℝ) / (Fintype.card Person : ℝ) := by
    rw [chance, uniformLaw, expect_finiteLaw, Fintype.sum_option]; simp only [uniformVictims, uniformWeight, Bool.false_eq_true, decide_eq_false_iff_not, not_false_eq_true, ite_false, mul_zero, zero_add, decide_eq_true_eq]
    rw [show (fun S : KSubsets Person k => (p / ((Fintype.card Person).choose k : ℝ)) * (if i ∈ S.1 then 1 else 0)) = (fun S => (p / ((Fintype.card Person).choose k : ℝ)) *
      (if i ∈ S.1 then (1 : ℝ) else 0)) from rfl]
    rw [← Finset.mul_sum, Finset.univ_eq_attach]; rw [Finset.sum_attach (Finset.univ.powersetCard k) (fun S : Finset Person => if i ∈ S then (1 : ℝ) else 0)]
    rw [show (Finset.univ.powersetCard k).sum (fun S => if i ∈ S then (1 : ℝ) else 0) = (((Finset.univ.powersetCard k).filter fun S : Finset Person => i ∈ S).card : ℝ) by
      exact Finset.sum_boole _ _]
    rw [hcard]; have hchooseR : (Fintype.card Person : ℝ) * ((Fintype.card Person - 1).choose (k - 1) : ℝ) = ((Fintype.card Person).choose k : ℝ) * (k : ℝ) := by exact_mod_cast hchoose
    field_simp [hNR, hcR]; linear_combination p * hchooseR
  exact ⟨hmarg, hmean, htail⟩
-- With false outcome the victims are `S`; with true outcome they are everybody.
def thresholdVictims (S : Finset ι) (b : Bool) (i : ι) : Bool := if b then true else decide (i ∈ S)
theorem victims_threshold (S : Finset ι) (b : Bool) : victims (thresholdVictims S) b = if b then Fintype.card ι else S.card := by
  cases b <;> simp [victims, thresholdVictims]
theorem exists_threshold_subset {k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ Fintype.card ι) : ∃ S : Finset ι, S.card = k - 1 := by
  obtain ⟨S, _, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι)) (n := k - 1)
    (by simpa using (show k - 1 ≤ Fintype.card ι by omega))
  exact ⟨S, hS⟩
theorem thresholdLaw_counts {S : Finset ι} {k : ℕ} {δ : ℝ} (hS : S.card = k - 1) (hk : 2 ≤ k) (hkN : k ≤ Fintype.card ι) : meanVictims (commonLaw δ) (thresholdVictims S) = ((k : ℝ) - 1) * (1 - δ) + (Fintype.card ι : ℝ) * δ ∧ chance (commonLaw δ) (fun b => k ≤ victims (thresholdVictims S) b) = δ := by
  have hcardR : (S.card : ℝ) = (k : ℝ) - 1 := by
    rw [hS, Nat.cast_sub (show 1 ≤ k by omega)]; norm_num
  have hmean : meanVictims (commonLaw δ) (thresholdVictims S) = ((k : ℝ) - 1) * (1 - δ) + (Fintype.card ι : ℝ) * δ := by
    rw [show meanVictims (commonLaw δ) (thresholdVictims S) = (S.card : ℝ) * (1 - δ) + (Fintype.card ι : ℝ) * δ by
        simp [meanVictims, commonLaw, Meas.expect_add, Meas.expect_smul, victims_threshold]; ring]
    rw [hcardR]
  have htrue : k ≤ victims (thresholdVictims S) true := by
    simp [victims_threshold, hkN]
  have hfalse : ¬k ≤ victims (thresholdVictims S) false := by
    simp only [victims_threshold, Bool.false_eq_true, ite_false, hS]; omega
  have htail : chance (commonLaw δ) (fun b => k ≤ victims (thresholdVictims S) b) = δ := by
    simp [chance, commonLaw, Meas.expect_add, Meas.expect_smul, htrue, hfalse]
  exact ⟨hmean, htail⟩
section GroupFailure
variable {Γ Rb : Type} [Fintype Γ] [DecidableEq Γ] [Fintype Rb] [DecidableEq Rb]
-- Failure events of the groups are independent: the chance of every finite conjunction is the product of the single chances.
def IndepEvents (μ : Meas ℝ Ω) (F : Γ → Ω → Bool) : Prop := ∀ S : Finset Γ, chance μ (fun ω => ∀ γ ∈ S, F γ ω = true) =
    ∏ γ ∈ S, chance μ (fun ω => F γ ω = true)
-- The robots that belong to group `γ`.
def groupFiber (groupOf : Rb → Γ) (γ : Γ) : Finset Rb := Finset.univ.filter fun r => groupOf r = γ
-- A group fails in an outcome when at least one of its robots fails.
def groupFails (groupOf : Rb → Γ) (fail : Ω → Rb → Bool) (γ : Γ) (ω : Ω) : Bool := decide (∃ r ∈ groupFiber groupOf γ, fail ω r = true)
-- The failed robots in an outcome.
def failedRobots (fail : Ω → Rb → Bool) (ω : Ω) : Finset Rb := Finset.univ.filter fun r => fail ω r = true
-- The failed groups in an outcome.
def failedGroups (groupOf : Rb → Γ) (fail : Ω → Rb → Bool) (ω : Ω) : Finset Γ := Finset.univ.filter fun γ => groupFails groupOf fail γ ω = true
-- A failed robot harms at most `c` persons, and every victim is harmed by some failed robot.
def RobotVictimBound (fail : Ω → Rb → Bool) (harm : Ω → Rb → Finset ι) (v : Ω → ι → Bool) (c : ℕ) : Prop := (∀ ω r, (harm ω r).card ≤ c) ∧
    ∀ ω i, v ω i = true → ∃ r, fail ω r = true ∧ i ∈ harm ω r
theorem failedRobots_subset_biUnion (groupOf : Rb → Γ) (fail : Ω → Rb → Bool) (ω : Ω) : failedRobots fail ω ⊆ (failedGroups groupOf fail ω).biUnion (groupFiber groupOf) := by
  intro r hr; rw [failedRobots, Finset.mem_filter] at hr
  have hg : groupFails groupOf fail (groupOf r) ω = true := by
    rw [groupFails]; exact decide_eq_true ⟨r, by simp [groupFiber], hr.2⟩
  rw [Finset.mem_biUnion]; exact ⟨groupOf r, by simp [failedGroups, hg], by simp [groupFiber]⟩
theorem victims_le_c_mul_groupFailCount {groupOf : Rb → Γ} {fail : Ω → Rb → Bool} {harm : Ω → Rb → Finset ι} {v : Ω → ι → Bool} {c g : ℕ} (hbound : RobotVictimBound fail harm v c) (hgroup : ∀ γ, (groupFiber groupOf γ).card ≤ g) (ω : Ω) : victims v ω ≤ c * g * (failedGroups groupOf fail ω).card := by
  classical
  let U : Finset ι := (failedRobots fail ω).biUnion fun r => harm ω r
  have hUsub : (Finset.univ.filter fun i => v ω i = true) ⊆ U := by
    intro i hi; rw [Finset.mem_filter] at hi
    obtain ⟨r, hrf, hri⟩ := hbound.2 ω i hi.2
    rw [Finset.mem_biUnion]; exact ⟨r, by simp [failedRobots, hrf], hri⟩
  have hcardV : victims v ω ≤ U.card := by
    unfold victims; exact Finset.card_le_card hUsub
  have hcardU : U.card ≤ ∑ r ∈ failedRobots fail ω, (harm ω r).card := Finset.card_biUnion_le
  have hsum : ∑ r ∈ failedRobots fail ω, (harm ω r).card ≤ c * (failedRobots fail ω).card := by
    calc
      _ ≤ ∑ _r ∈ failedRobots fail ω, c := Finset.sum_le_sum fun r _ => hbound.1 ω r
      _ = c * (failedRobots fail ω).card := by
        simp [Finset.sum_const, mul_comm]
  have hfr : (failedRobots fail ω).card ≤ ((failedGroups groupOf fail ω).biUnion (groupFiber groupOf)).card :=
    Finset.card_le_card (failedRobots_subset_biUnion groupOf fail ω)
  have hfr2 : ((failedGroups groupOf fail ω).biUnion (groupFiber groupOf)).card ≤ ∑ γ ∈ failedGroups groupOf fail ω, (groupFiber groupOf γ).card :=
    Finset.card_biUnion_le
  have hfr3 : ∑ γ ∈ failedGroups groupOf fail ω, (groupFiber groupOf γ).card ≤ g * (failedGroups groupOf fail ω).card := by
    calc
      _ ≤ ∑ _γ ∈ failedGroups groupOf fail ω, g := Finset.sum_le_sum fun γ _ => hgroup γ
      _ = g * (failedGroups groupOf fail ω).card := by
        simp [Finset.sum_const, mul_comm]
  calc
    victims v ω ≤ U.card := hcardV
    _ ≤ ∑ r ∈ failedRobots fail ω, (harm ω r).card := hcardU
    _ ≤ c * (failedRobots fail ω).card := hsum
    _ ≤ c * (g * (failedGroups groupOf fail ω).card) := Nat.mul_le_mul_left c (hfr.trans (hfr2.trans hfr3))
    _ = c * g * (failedGroups groupOf fail ω).card := by rw [Nat.mul_assoc]
theorem chance_many_groups_le {μ : Meas ℝ Ω} (hμ : Meas.IsProb μ) {F : Γ → Ω → Bool} (hInd : IndepEvents μ F) {q : ℝ} (hq0 : 0 ≤ q) (hq : ∀ γ, chance μ (fun ω => F γ ω = true) ≤ q) (m : ℕ) : chance μ (fun ω => m ≤ (Finset.univ.filter fun γ => F γ ω = true).card) ≤ ((Fintype.card Γ).choose m : ℝ) * q ^ m := by
  classical
  let Sub := KSubsets Γ m
  let U : Ω → Prop := fun ω => ∃ S : Sub, ∀ γ ∈ S.1, F γ ω = true
  have hsub : ∀ ω, m ≤ (Finset.univ.filter fun γ => F γ ω = true).card → U ω := by
    intro ω hω
    let A := Finset.univ.filter fun γ => F γ ω = true
    have hA : m ≤ A.card := by simpa [A] using hω
    obtain ⟨T, hTA, hTc⟩ := Finset.exists_subset_card_eq (s := A) hA
    refine ⟨⟨T, ?_⟩, ?_⟩
    · rw [Finset.mem_powersetCard]; exact ⟨by simp, hTc⟩
    · intro γ hγ; have hmem : γ ∈ A := hTA hγ
      exact (Finset.mem_filter.1 hmem).2
  have h1 : chance μ (fun ω => m ≤ (Finset.univ.filter fun γ => F γ ω = true).card) ≤ chance μ U :=
    chance_mono hμ hsub
  have h2 : chance μ U ≤ ∑ S : Sub, chance μ (fun ω => ∀ γ ∈ S.1, F γ ω = true) := by
    simpa [U] using chance_exists_le_sum hμ (fun S : Sub => fun ω => ∀ γ ∈ S.1, F γ ω = true)
  have h3 : ∑ S : Sub, chance μ (fun ω => ∀ γ ∈ S.1, F γ ω = true) ≤ ∑ _S : Sub, q ^ m := by
    apply Finset.sum_le_sum; intro S _; have hprod_le : ∀ T : Finset Γ, ∏ γ ∈ T, chance μ (fun ω => F γ ω = true) ≤ ∏ _γ ∈ T, q := by
      intro T; induction T using Finset.induction_on with
      | empty => simp
      | insert a T ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]; exact mul_le_mul (hq a) ih (Finset.prod_nonneg fun γ _ => chance_nonneg hμ _) hq0
    have hprod : ∏ γ ∈ S.1, chance μ (fun ω => F γ ω = true) ≤ q ^ m := by
      calc
        _ ≤ ∏ _γ ∈ S.1, q := hprod_le S.1
        _ = q ^ S.1.card := by simp
        _ = q ^ m := by rw [(Finset.mem_powersetCard.1 S.2).2]
    exact (hInd S.1).le.trans hprod
  calc
    chance μ (fun ω => m ≤ (Finset.univ.filter fun γ => F γ ω = true).card)
        ≤ chance μ U := h1
    _ ≤ ∑ S : Sub, chance μ (fun ω => ∀ γ ∈ S.1, F γ ω = true) := h2
    _ ≤ ∑ _S : Sub, q ^ m := h3
    _ = (Fintype.card Sub : ℝ) * q ^ m := by simp
    _ = ((Fintype.card Γ).choose m : ℝ) * q ^ m := by
      rw [show Fintype.card Sub = (Fintype.card Γ).choose m from card_kSubsets Γ m]
theorem chance_many_victims_le {μ : Meas ℝ Ω} (hμ : Meas.IsProb μ) {groupOf : Rb → Γ} {fail : Ω → Rb → Bool} {harm : Ω → Rb → Finset ι} {v : Ω → ι → Bool} {c g k : ℕ} {q : ℝ} (hbound : RobotVictimBound fail harm v c) (hgroup : ∀ γ, (groupFiber groupOf γ).card ≤ g) (hInd : IndepEvents μ (groupFails groupOf fail)) (hq0 : 0 ≤ q) (hq : ∀ γ, chance μ (fun ω => groupFails groupOf fail γ ω = true) ≤ q) : chance μ (fun ω => k ≤ victims v ω) ≤ ((Fintype.card Γ).choose (k ⌈/⌉ (c * g)) : ℝ) * q ^ (k ⌈/⌉ (c * g)) := by
  classical
  by_cases hcg : c * g = 0
  · have hm : k ⌈/⌉ (c * g) = 0 := by rw [hcg, ceilDiv_zero]
    rw [hm]
    have hrhs : ((Fintype.card Γ).choose 0 : ℝ) * q ^ 0 = 1 := by simp
    rw [hrhs]; exact chance_le_one hμ _
  · have hcgpos : 0 < c * g := Nat.pos_of_ne_zero hcg; have hsub : ∀ ω, k ≤ victims v ω → k ⌈/⌉ (c * g) ≤ (failedGroups groupOf fail ω).card := by
      intro ω hω
      have hle := (victims_le_c_mul_groupFailCount hbound hgroup ω).trans' hω
      have hle' : k ≤ (c * g) * (failedGroups groupOf fail ω).card := by
        simpa [Nat.mul_assoc] using hle
      exact (ceilDiv_le_iff_le_mul hcgpos).2 hle'
    refine (chance_mono hμ (fun ω hω => hsub ω hω)).trans ?_; simpa [failedGroups, groupFails] using chance_many_groups_le hμ hInd hq0 hq (k ⌈/⌉ (c * g))
theorem chance_mixture_le {μ μ₀ μ₁ : Meas ℝ Ω} {γ : ℝ} (hμ₀ : Meas.IsProb μ₀) (hμ₁ : Meas.IsProb μ₁) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hμ : μ = (1 - γ) • μ₀ + γ • μ₁) (E : Ω → Prop) : chance μ E ≤ chance μ₀ E + γ := by
  have hc0 : 0 ≤ chance μ₀ E := chance_nonneg hμ₀ E
  have hc1 : chance μ₁ E ≤ 1 := chance_le_one hμ₁ E
  have hlin : chance μ E = (1 - γ) * chance μ₀ E + γ * chance μ₁ E := by
    rw [chance, hμ, Meas.expect_add, Meas.expect_smul, Meas.expect_smul]; simp [chance, smul_eq_mul]
  rw [hlin]; nlinarith
theorem chance_many_victims_with_common_le {μ μ₀ μ₁ : Meas ℝ Ω} {γ : ℝ} (hμ₀ : Meas.IsProb μ₀) (hμ₁ : Meas.IsProb μ₁) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hμ : μ = (1 - γ) • μ₀ + γ • μ₁) {groupOf : Rb → Γ} {fail : Ω → Rb → Bool} {harm : Ω → Rb → Finset ι} {v : Ω → ι → Bool} {c g k : ℕ} {q : ℝ} (hbound : RobotVictimBound fail harm v c) (hgroup : ∀ γ', (groupFiber groupOf γ').card ≤ g) (hInd : IndepEvents μ₀ (groupFails groupOf fail)) (hq0 : 0 ≤ q) (hq : ∀ γ', chance μ₀ (fun ω => groupFails groupOf fail γ' ω = true) ≤ q) : chance μ (fun ω => k ≤ victims v ω) ≤ ((Fintype.card Γ).choose (k ⌈/⌉ (c * g)) : ℝ) * q ^ (k ⌈/⌉ (c * g)) + γ := by
  calc
    chance μ (fun ω => k ≤ victims v ω) ≤ chance μ₀ (fun ω => k ≤ victims v ω) + γ := chance_mixture_le hμ₀ hμ₁ hγ0 hγ1 hμ _
    _ ≤ ((Fintype.card Γ).choose (k ⌈/⌉ (c * g)) : ℝ) * q ^ (k ⌈/⌉ (c * g)) + γ := add_le_add (chance_many_victims_le (k := k) hμ₀ hbound hgroup hInd hq0 hq) le_rfl
end GroupFailure
section Sharing
-- The weight of one Boolean failure: `p` for failure and `1 - p` otherwise.
def bernoulliWeight (p : ℝ) : Bool → ℝ
  | true => p
  | false => 1 - p
-- The finite law of `N` independent Boolean failures with chance `p`.
noncomputable def bernoulliLaw (ι : Type) [Fintype ι] [DecidableEq ι] (p : ℝ) : Meas ℝ (ι → Bool) := finiteLaw fun θ => ∏ i, bernoulliWeight p (θ i)
theorem expect_bernoulliLaw (p : ℝ) (F : (ι → Bool) → ℝ) : Meas.expect (bernoulliLaw ι p) F = ∑ θ : ι → Bool, (∏ i, bernoulliWeight p (θ i)) * F θ := by
  rw [bernoulliLaw, expect_finiteLaw]
theorem bernoulliLaw_isProb {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Meas.IsProb (bernoulliLaw ι p) := by
  classical
  rw [bernoulliLaw]; apply finiteLaw_isProb
  · intro θ
    exact Finset.prod_nonneg fun i _ => by
      cases θ i <;> simp [bernoulliWeight, hp0, sub_nonneg.2 hp1]
  · let h := Finset.prod_univ_sum (t := fun _ : ι => (Finset.univ : Finset Bool)) (f := fun _ b => bernoulliWeight p b)
    calc
      ∑ θ : ι → Bool, (∏ i, bernoulliWeight p (θ i))
          = ∑ θ ∈ Fintype.piFinset (fun _ : ι => (Finset.univ : Finset Bool)), ∏ i, bernoulliWeight p (θ i) := by rw [Fintype.piFinset_univ]
      _ = ∏ _i : ι, ∑ b ∈ (Finset.univ : Finset Bool), bernoulliWeight p b := h.symm
      _ = 1 := by
        simp [bernoulliWeight, Fintype.sum_bool]
theorem expect_prod_bernoulliLaw (p : ℝ) (S : Finset ι) (G : ι → Bool → ℝ) : Meas.expect (bernoulliLaw ι p) (fun θ => ∏ i ∈ S, G i (θ i)) = ∏ i ∈ S, ∑ b : Bool, bernoulliWeight p b * G i b := by
  classical
  rw [expect_bernoulliLaw]
  let g : ι → Bool → ℝ := fun i b => if i ∈ S then G i b else 1
  have hgdiff : ∀ θ : ι → Bool, ∏ i, g i (θ i) = ∏ i ∈ S, G i (θ i) := by
    intro θ
    calc
      ∏ i, g i (θ i) = ∏ i, (if i ∈ S then G i (θ i) else 1) := rfl
      _ = ∏ i ∈ S, G i (θ i) := by
        rw [Finset.prod_ite_mem]
        simp
  have hpoint : ∀ θ : ι → Bool, (∏ i, bernoulliWeight p (θ i)) * (∏ i ∈ S, G i (θ i)) =
        ∏ i, (bernoulliWeight p (θ i) * g i (θ i)) := by
    intro θ; rw [Finset.prod_mul_distrib, hgdiff θ]
  calc
    ∑ θ : ι → Bool, (∏ i, bernoulliWeight p (θ i)) * (∏ i ∈ S, G i (θ i))
        = ∑ θ : ι → Bool, ∏ i, (bernoulliWeight p (θ i) * g i (θ i)) := Finset.sum_congr rfl fun θ _ => hpoint θ
    _ = ∑ θ ∈ Fintype.piFinset (fun _ : ι => (Finset.univ : Finset Bool)), ∏ i, (bernoulliWeight p (θ i) * g i (θ i)) := by rw [Fintype.piFinset_univ]
    _ = ∏ i : ι, ∑ b ∈ (Finset.univ : Finset Bool), bernoulliWeight p b * g i b :=
      (Finset.prod_univ_sum (t := fun _ : ι => (Finset.univ : Finset Bool)) (f := fun (i : ι) (b : Bool) => bernoulliWeight p b * g i b)).symm
    _ = ∏ i : ι, ∑ b ∈ (Finset.univ : Finset Bool), (if i ∈ S then bernoulliWeight p b * G i b else bernoulliWeight p b) := by
      apply Finset.prod_congr rfl; intro i _; by_cases hi : i ∈ S <;> simp [g, hi]
    _ = ∏ i ∈ S, ∑ b ∈ (Finset.univ : Finset Bool), bernoulliWeight p b * G i b := by
      have hrewrite : ∏ i : ι, ∑ b ∈ (Finset.univ : Finset Bool), (if i ∈ S then bernoulliWeight p b * G i b else bernoulliWeight p b) =
          ∏ i : ι, (if i ∈ S then
            ∑ b ∈ (Finset.univ : Finset Bool), bernoulliWeight p b * G i b else 1) := by
        apply Finset.prod_congr rfl; intro i _; by_cases hi : i ∈ S
        · simp [hi]
        · simp [hi, bernoulliWeight, Fintype.sum_bool]
      rw [hrewrite, Finset.prod_ite_mem]
      simp
theorem chance_bernoulli_all_true (p : ℝ) (S : Finset ι) : chance (bernoulliLaw ι p) (fun θ : ι → Bool => ∀ i ∈ S, θ i = true) = p ^ S.card := by
  classical
  have hF : (fun θ : ι → Bool => if (∀ i ∈ S, θ i = true) then (1 : ℝ) else 0) = (fun θ : ι → Bool => ∏ i ∈ S, if θ i = true then (1 : ℝ) else 0) := by
    funext θ; by_cases hall : ∀ i ∈ S, θ i = true
    · rw [if_pos hall]; exact (Finset.prod_eq_one fun i hi => by simp [hall i hi]).symm
    · have hnot : ∃ i ∈ S, θ i ≠ true := by
        by_contra hc; apply hall; intro i hi; by_contra hib; exact hc ⟨i, hi, hib⟩
      obtain ⟨i, hi, hib⟩ := hnot
      rw [if_neg hall]; exact (Finset.prod_eq_zero hi (by simp [hib])).symm
  calc
    chance (bernoulliLaw ι p) (fun θ : ι → Bool => ∀ i ∈ S, θ i = true) = Meas.expect (bernoulliLaw ι p) (fun θ => ∏ i ∈ S, if θ i = true then (1 : ℝ) else 0) := by
      rw [chance_eq_expect_ite, hF]
    _ = ∏ i ∈ S, ∑ b : Bool, bernoulliWeight p b * (if b = true then (1 : ℝ) else 0) := expect_prod_bernoulliLaw p S (fun _ b => if b = true then (1 : ℝ) else 0)
    _ = ∏ _i ∈ S, p := by
      apply Finset.prod_congr rfl; intro i _; simp [bernoulliWeight, Fintype.sum_bool]
    _ = p ^ S.card := by simp
theorem chance_bernoulli_true (p : ℝ) (i : ι) : chance (bernoulliLaw ι p) (fun θ : ι → Bool => θ i = true) = p := by
  simpa using chance_bernoulli_all_true (ι := ι) p {i}
theorem bernoulliLaw_indep (p : ℝ) : IndepEvents (bernoulliLaw ι p) (fun (i : ι) (θ : ι → Bool) => θ i) := by
  intro S; rw [chance_bernoulli_all_true]; symm
  calc
    ∏ i ∈ S, chance (bernoulliLaw ι p) (fun θ : ι → Bool => θ i = true)
        = ∏ _i ∈ S, p := Finset.prod_congr rfl fun i _ => chance_bernoulli_true p i
    _ = p ^ S.card := by simp
-- A victim is exactly a robot whose Boolean failure is true.
def indepVictims (θ : ι → Bool) (i : ι) : Bool := θ i
theorem meanVictims_bernoulliLaw (p : ℝ) : meanVictims (bernoulliLaw ι p) indepVictims = (Fintype.card ι : ℝ) * p := by
  rw [meanVictims_eq_sum]; have hchance : ∀ i : ι, chance (bernoulliLaw ι p) (fun θ => indepVictims θ i = true) = p := by
    intro i
    simpa [indepVictims] using chance_bernoulli_true (ι := ι) p i
  calc
    ∑ i : ι, chance (bernoulliLaw ι p) (fun θ => indepVictims θ i = true)
        = ∑ _i : ι, p := Finset.sum_congr rfl fun i _ => hchance i
    _ = (Fintype.card ι : ℝ) * p := by simp [Finset.sum_const, mul_comm]
def indepTail (p : ℝ) (k : ℕ) : ℝ := chance (bernoulliLaw ι p) (fun θ : ι → Bool => k ≤ victims (indepVictims (ι := ι)) θ)
theorem common_mean_lt_indep_iff {p r : ℝ} (hN : 0 < Fintype.card ι) : meanVictims (commonLaw r) (allVictims (ι := ι)) < meanVictims (bernoulliLaw ι p) indepVictims ↔ r < p := by
  have hN0 : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast hN
  have hm := (commonLaw_counts (ι := ι) (p := r) (k := 1) (by omega) (by omega)).1
  rw [hm, meanVictims_bernoulliLaw]
  constructor
  · intro h; exact (mul_lt_mul_iff_of_pos_left hN0).1 h
  · intro h; exact mul_lt_mul_of_pos_left h hN0
theorem common_tail_lt_indep_iff {p r : ℝ} {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ Fintype.card ι) : chance (commonLaw r) (fun b => k ≤ victims (allVictims (ι := ι)) b) < indepTail (ι := ι) p k ↔ r < indepTail (ι := ι) p k := by
  have hc := (commonLaw_counts (ι := ι) (p := r) (k := k) hk1 hkN).2.2
  rw [hc]
theorem victims_eq_card_iff (v : Ω → ι → Bool) (ω : Ω) : victims v ω = Fintype.card ι ↔ ∀ i, v ω i = true := by
  classical
  constructor
  · intro h i; by_contra hi
    have hsub : (Finset.univ.filter fun j => v ω j = true) ⊆ Finset.univ.erase i := by
      intro j hj; rw [Finset.mem_filter] at hj; rw [Finset.mem_erase]; exact ⟨fun hji => by subst hji; exact hi hj.2, Finset.mem_univ _⟩
    have hc := Finset.card_le_card hsub
    rw [show (Finset.univ.filter fun j => v ω j = true).card = Fintype.card ι from h, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ] at hc
    have hpos : 0 < (Finset.univ : Finset ι).card := Finset.card_pos.mpr ⟨i, Finset.mem_univ i⟩
    rw [Finset.card_univ] at hpos; omega
  · intro h
    have hf : (Finset.univ.filter fun j => v ω j = true) = Finset.univ := by
      ext i; simp [h i]
    simpa [victims, hf]
theorem indepTail_card (p : ℝ) : indepTail (ι := ι) p (Fintype.card ι) = p ^ Fintype.card ι := by
  unfold indepTail; have hcongr : ∀ θ : ι → Bool, (Fintype.card ι ≤ victims (indepVictims (ι := ι)) θ) ↔
        (∀ i ∈ (Finset.univ : Finset ι), θ i = true) := by
    intro θ
    constructor
    · intro h
      have heq : victims (indepVictims (ι := ι)) θ = Fintype.card ι := le_antisymm (victims_le_card _ _) h
      intro i _
      exact (victims_eq_card_iff (indepVictims (ι := ι)) θ).1 heq i
    · intro h
      have hall : ∀ i, indepVictims (ι := ι) θ i = true := fun i => h i (Finset.mem_univ i)
      rw [(victims_eq_card_iff (indepVictims (ι := ι)) θ).2 hall]
  rw [chance_congr hcongr]
  simpa using chance_bernoulli_all_true (ι := ι) p (Finset.univ : Finset ι)
theorem indepTail_two (p : ℝ) : indepTail (ι := Fin 2) p 2 = p ^ 2 := by
  simpa using indepTail_card (ι := Fin 2) p
theorem sharing_tradeoff_two : meanVictims (commonLaw (3 / 10)) (allVictims (ι := Fin 2)) < meanVictims (bernoulliLaw (Fin 2) (1 / 2)) indepVictims ∧ indepTail (ι := Fin 2) (1 / 2) 2 < chance (commonLaw (3 / 10)) (fun b => 2 ≤ victims (allVictims (ι := Fin 2)) b) := by
  constructor
  · rw [meanVictims_bernoulliLaw, (commonLaw_counts (ι := Fin 2) (p := 3 / 10) (k := 1) (by norm_num) (by norm_num)).1]
    norm_num
  · rw [indepTail_two, (commonLaw_counts (ι := Fin 2) (p := 3 / 10) (k := 2) (by norm_num) (by norm_num)).2.2]
    norm_num
theorem sharing_boundary_two : indepTail (ι := Fin 2) (1 / 2) 2 = chance (commonLaw (1 / 4)) (fun b => 2 ≤ victims (allVictims (ι := Fin 2)) b) := by
  rw [indepTail_two, (commonLaw_counts (ι := Fin 2) (p := 1 / 4) (k := 2) (by norm_num) (by norm_num)).2.2]
  norm_num
theorem sharing_thousand : meanVictims (commonLaw (1 / 10000)) (allVictims (ι := Fin 1000)) < meanVictims (bernoulliLaw (Fin 1000) (1 / 1000)) indepVictims ∧ indepTail (ι := Fin 1000) (1 / 1000) 1000 < chance (commonLaw (1 / 10000)) (fun b => 1000 ≤ victims (allVictims (ι := Fin 1000)) b) := by
  constructor
  · rw [meanVictims_bernoulliLaw, (commonLaw_counts (ι := Fin 1000) (p := 1 / 10000) (k := 1) (by norm_num) (by norm_num)).1]
    norm_num
  · have hTail := indepTail_card (ι := Fin 1000) (1 / 1000); simp only [Fintype.card_fin] at hTail
    rw [hTail, (commonLaw_counts (ι := Fin 1000) (p := 1 / 10000) (k := 1000) (by norm_num) (by norm_num)).2.2]
    have hpow : (1 / 1000 : ℝ) ^ 1000 ≤ (1 / 1000 : ℝ) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num)
    have hsmall : (1 / 1000 : ℝ) ^ 2 < 1 / 10000 := by norm_num
    calc (1 / 1000 : ℝ) ^ 1000 ≤ (1 / 1000 : ℝ) ^ 2 := hpow
      _ < 1 / 10000 := hsmall
end Sharing
section WholePlay
variable {H A Ar Rb Act B Γ Θ ι : Type} {St : ι → Type}
theorem endMean_mono {N : OpenHier H A Ar ι St} (hN : N.Ok) (hS : N.Sound) {p : Sit ι St → Ar → ℝ} (hp : N.Laws p) {f g : Sit ι St → ℝ} (h : ∀ s, f s ≤ g s) (s : Sit ι St) : N.endMean f p s ≤ N.endMean g p s := by
  refine OpenHier.hier_induction hN (T := fun s => N.endMean f p s ≤ N.endMean g p s) (fun s μ hμ ih => ?_) (fun s hs he => ?_) (fun s hs ih => ?_) s
  · rw [OpenHier.endMean, OpenHier.endMean, OpenHier.back_hand hN _ _ p hμ, OpenHier.back_hand hN _ _ p hμ]
    exact Meas.expect_mono (hS.handed s μ hμ).1 ih
  · rw [OpenHier.endMean, OpenHier.endMean, OpenHier.back_edge _ _ p hs he, OpenHier.back_edge _ _ p hs he]
    exact h s
  · rw [OpenHier.endMean_move hN _ p hs, OpenHier.endMean_move hN _ p hs]; apply OpenHier.meanAct_mono (hp s hs); intro a ha; refine OpenHier.after_mono hS hs ha fun ix up e m hm => ?_; subst e; exact ih _ (hN.act ix.1 ix.2 up hs.1 hs.2 a ha m hm)
theorem mul_endMean_tail_le_endMean {N : OpenHier H A Ar ι St} (hN : N.Ok) (hS : N.Sound) {p : Sit ι St → Ar → ℝ} (hp : N.Laws p) (X : Sit ι St → ℕ) (k : ℕ) (s : Sit ι St) : (k : ℝ) * N.endMean (fun s => if k ≤ X s then (1 : ℝ) else 0) p s ≤ N.endMean (fun s => (X s : ℝ)) p s := by
  have hpoint : ∀ s, (k : ℝ) * (if k ≤ X s then (1 : ℝ) else 0) ≤ (X s : ℝ) := by
    intro s; by_cases h : k ≤ X s
    · simpa only [h, ite_true, mul_one] using (Nat.cast_le.2 h : (k : ℝ) ≤ (X s : ℝ))
    · simp [h, Nat.cast_nonneg]
  have hm := endMean_mono hN hS hp hpoint s
  have hlin := OpenHier.endMean_lin hN (fun s => if k ≤ X s then (1 : ℝ) else 0) (fun _ => (0 : ℝ)) (k : ℝ) 0 p s
  simp only [mul_zero, zero_mul, add_zero] at hlin; rwa [hlin] at hm
theorem endMean_tail_le_div {N : OpenHier H A Ar ι St} (hN : N.Ok) (hS : N.Sound) {p : Sit ι St → Ar → ℝ} (hp : N.Laws p) (X : Sit ι St → ℕ) {k : ℕ} (hk : 0 < k) (s : Sit ι St) {B : ℝ} (hB : N.endMean (fun s => (X s : ℝ)) p s ≤ B) : N.endMean (fun s => if k ≤ X s then (1 : ℝ) else 0) p s ≤ B / k := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  rw [le_div_iff₀ hkR, mul_comm]; exact (mul_endMean_tail_le_endMean hN hS hp X k s).trans hB
theorem team_endMean_tail_le_div {T : Team H A Rb Act B Γ Θ ι St} [Fintype Rb] [DecidableEq Rb] [DecidableEq Act] {p : Sit ι St → Rb → Act → ℝ} {c : Sit ι St → Rb → Act} (X : Sit ι St → ℕ) {k : ℕ} (hk : 0 < k) (hT : T.Ok) (hS : T.hier.Sound) (hp : ∀ s, T.hier.Moves s → p s ∈ lawsOf (T.menu s)) (hf : T.Keeps c (fun s => (X s : ℝ))) (s : Sit ι St) : T.hier.endMean (fun s => if k ≤ X s then (1 : ℝ) else 0) (together p) s ≤ ((X s : ℝ) + T.hier.playSum (fun s _ => ∑ i, ∑ x ∈ T.menu s i, p s i x * T.chargeFor c (fun s => (X s : ℝ)) s i x) (together p) s) / k := by
  refine endMean_tail_le_div hT.hier hS (fun s hs => hT.laws hs (hp s hs)) X hk s ?_; exact Team.rise_le_charges hT hS hp hf s
end WholePlay
section Sharpness
theorem bernoulli_sharp_each_person_mean {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) : Meas.IsProb (bernoulliLaw ι δ) ∧ (∀ i, chance (bernoulliLaw ι δ) (fun θ => indepVictims θ i = true) = δ) ∧ meanVictims (bernoulliLaw ι δ) indepVictims = (Fintype.card ι : ℝ) * δ := by
  refine ⟨bernoulliLaw_isProb hδ0 hδ1, ?_, meanVictims_bernoulliLaw δ⟩; intro i
  simpa [indepVictims] using chance_bernoulli_true (ι := ι) δ i
theorem singletonLaw_sharp_each_person_somebody {δ : ℝ} (hδ0 : 0 ≤ δ) (hN : 0 < Fintype.card ι) (i : ι) : Meas.IsProb (singletonLaw (ι := ι) (min 1 ((Fintype.card ι : ℝ) * δ))) ∧ (∀ j, chance (singletonLaw (ι := ι) (min 1 ((Fintype.card ι : ℝ) * δ))) (fun o => singletonVictims o j = true) ≤ δ) ∧ chance (singletonLaw (ι := ι) (min 1 ((Fintype.card ι : ℝ) * δ))) (fun o => 1 ≤ victims singletonVictims o) = min 1 ((Fintype.card ι : ℝ) * δ) := by
  let N : ℝ := Fintype.card ι
  let p : ℝ := min 1 (N * δ)
  have hN0 : (0 : ℝ) < N := by dsimp [N]; exact_mod_cast hN
  have hp0 : 0 ≤ p := le_min zero_le_one (mul_nonneg hN0.le hδ0)
  have hp1 : p ≤ 1 := min_le_left _ _
  have hc (j : ι) := singletonLaw_counts (ι := ι) (p := p) hN j (k := 2) (by norm_num)
  change Meas.IsProb (singletonLaw (ι := ι) p) ∧ (∀ j, chance (singletonLaw (ι := ι) p) (fun o => singletonVictims o j = true) ≤ δ) ∧
    chance (singletonLaw (ι := ι) p) (fun o => 1 ≤ victims singletonVictims o) = p
  refine ⟨singletonLaw_isProb hp0 hp1 hN, ?_, (hc i).2.2.1⟩; intro j; rw [(hc j).1]; change p / N ≤ δ; dsimp [p]; by_cases h : N * δ ≤ 1
  · rw [min_eq_right h]
    have heq : N * δ / N = δ := by field_simp [ne_of_gt hN0]
    exact heq.le
  · have h1 : 1 ≤ N * δ := (lt_of_not_ge h).le; rw [min_eq_left h1]; apply (div_le_iff₀ hN0).2; simpa [N, mul_comm] using h1
theorem uniformLaw_sharp_each_person_tail {δ : ℝ} {k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ Fintype.card ι) (hδ0 : 0 ≤ δ) (i : ι) : Meas.IsProb (uniformLaw ι k (min 1 ((Fintype.card ι : ℝ) * δ / k))) ∧ (∀ j, chance (uniformLaw ι k (min 1 ((Fintype.card ι : ℝ) * δ / k))) (fun o => uniformVictims ι k o j = true) ≤ δ) ∧ chance (uniformLaw ι k (min 1 ((Fintype.card ι : ℝ) * δ / k))) (fun o => k ≤ victims (uniformVictims ι k) o) = min 1 ((Fintype.card ι : ℝ) * δ / k) := by
  let N : ℝ := Fintype.card ι
  let p : ℝ := min 1 (N * δ / k)
  have hN : 0 < Fintype.card ι := by omega
  have hN0 : (0 : ℝ) < N := by dsimp [N]; exact_mod_cast hN
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hp0 : 0 ≤ p := le_min zero_le_one (div_nonneg (mul_nonneg hN0.le hδ0) hk0.le)
  have hp1 : p ≤ 1 := min_le_left _ _
  have hc (j : ι) := uniformLaw_counts (Person := ι) hk hkN j p
  change Meas.IsProb (uniformLaw ι k p) ∧ (∀ j, chance (uniformLaw ι k p) (fun o => uniformVictims ι k o j = true) ≤ δ) ∧
    chance (uniformLaw ι k p) (fun o => k ≤ victims (uniformVictims ι k) o) = p
  refine ⟨uniformLaw_isProb hkN hp0 hp1, ?_, (hc i).2.2⟩; intro j; rw [(hc j).1]; change p * (k : ℝ) / N ≤ δ; dsimp [p]; by_cases h : N * δ / k ≤ 1
  · rw [min_eq_right h]
    have heq : N * δ / k * k / N = δ := by
      field_simp [ne_of_gt hN0, ne_of_gt hk0]
      <;> ring
    exact heq.le
  · have h1 : 1 ≤ N * δ / k := (lt_of_not_ge h).le; rw [min_eq_left h1, one_mul]; apply (div_le_iff₀ hN0).2
    have h' := (le_div_iff₀ hk0).1 h1
    simpa [N, mul_comm] using h'
theorem commonLaw_sharp_somebody {δ : ℝ} {k : ℕ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hk : 1 ≤ k) (hkN : k ≤ Fintype.card ι) : Meas.IsProb (commonLaw δ) ∧ meanVictims (commonLaw δ) (allVictims (ι := ι)) = (Fintype.card ι : ℝ) * δ ∧ chance (commonLaw δ) (fun b => 1 ≤ victims (allVictims (ι := ι)) b) = δ ∧ chance (commonLaw δ) (fun b => k ≤ victims (allVictims (ι := ι)) b) = δ := by
  exact ⟨commonLaw_isProb hδ0 hδ1, (commonLaw_counts hk hkN).1, (commonLaw_counts hk hkN).2.1, (commonLaw_counts hk hkN).2.2⟩
theorem commonLaw_sharp_mean {μ : ℝ} (hμ0 : 0 ≤ μ) (hN : 0 < Fintype.card ι) (hμN : μ ≤ (Fintype.card ι : ℝ)) : Meas.IsProb (commonLaw (μ / (Fintype.card ι : ℝ))) ∧ meanVictims (commonLaw (μ / (Fintype.card ι : ℝ))) (allVictims (ι := ι)) = μ := by
  have hN0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hN
  have hp0 : 0 ≤ μ / (Fintype.card ι : ℝ) := div_nonneg hμ0 hN0.le
  have hp1 : μ / (Fintype.card ι : ℝ) ≤ 1 := by
    apply (div_le_iff₀ hN0).2; simpa using hμN
  refine ⟨commonLaw_isProb hp0 hp1, ?_⟩
  rw [(commonLaw_counts (ι := ι) (p := μ / (Fintype.card ι : ℝ)) (k := 1) (by omega) (by omega)).1]
  field_simp [ne_of_gt hN0]
theorem singletonLaw_sharp_mean_somebody {μ : ℝ} (hμ0 : 0 ≤ μ) (hN : 0 < Fintype.card ι) (i : ι) : Meas.IsProb (singletonLaw (ι := ι) (min 1 μ)) ∧ meanVictims (singletonLaw (ι := ι) (min 1 μ)) singletonVictims ≤ μ ∧ chance (singletonLaw (ι := ι) (min 1 μ)) (fun o => 1 ≤ victims singletonVictims o) = min 1 μ := by
  have hp0 : 0 ≤ min 1 μ := le_min zero_le_one hμ0
  have hp1 : min 1 μ ≤ 1 := min_le_left _ _
  have hc := singletonLaw_counts (ι := ι) (p := min 1 μ) hN i (k := 2) (by norm_num)
  refine ⟨singletonLaw_isProb hp0 hp1 hN, ?_, hc.2.2.1⟩; rw [hc.2.1]; exact min_le_right _ _
theorem uniformLaw_sharp_mean_tail {μ : ℝ} {k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ Fintype.card ι) (hμ0 : 0 ≤ μ) (i : ι) : Meas.IsProb (uniformLaw ι k (min 1 (μ / k))) ∧ meanVictims (uniformLaw ι k (min 1 (μ / k))) (uniformVictims ι k) ≤ μ ∧ chance (uniformLaw ι k (min 1 (μ / k))) (fun o => k ≤ victims (uniformVictims ι k) o) = min 1 (μ / k) := by
  let p : ℝ := min 1 (μ / k)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hp0 : 0 ≤ p := le_min zero_le_one (div_nonneg hμ0 hk0.le)
  have hp1 : p ≤ 1 := min_le_left _ _
  have hc := uniformLaw_counts (Person := ι) hk hkN i p
  change Meas.IsProb (uniformLaw ι k p) ∧ meanVictims (uniformLaw ι k p) (uniformVictims ι k) ≤ μ ∧
    chance (uniformLaw ι k p) (fun o => k ≤ victims (uniformVictims ι k) o) = p
  refine ⟨uniformLaw_isProb hkN hp0 hp1, ?_, hc.2.2⟩; rw [hc.2.1]; dsimp [p]; by_cases h : μ / k ≤ 1
  · rw [min_eq_right h]
    have heq : μ / k * k = μ := by field_simp [ne_of_gt hk0]
    exact heq.le
  · have h1 : 1 ≤ μ / k := (lt_of_not_ge h).le; rw [min_eq_left h1, one_mul]; simpa using (le_div_iff₀ hk0).1 h1
theorem thresholdLaw_sharp_tail {S : Finset ι} {k : ℕ} {δ : ℝ} (hS : S.card = k - 1) (hk : 2 ≤ k) (hkN : k ≤ Fintype.card ι) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) : Meas.IsProb (commonLaw δ) ∧ chance (commonLaw δ) (fun b => k ≤ victims (thresholdVictims S) b) = δ ∧ meanVictims (commonLaw δ) (thresholdVictims S) = ((k : ℝ) - 1) * (1 - δ) + (Fintype.card ι : ℝ) * δ ∧ chance (commonLaw δ) (fun b => 1 ≤ victims (thresholdVictims S) b) = 1 := by
  have hc := thresholdLaw_counts (ι := ι) hS hk hkN (δ := δ)
  have htrue : 1 ≤ victims (thresholdVictims (ι := ι) S) true := by
    simp only [victims_threshold, ite_true]; omega
  have hfalse : 1 ≤ victims (thresholdVictims (ι := ι) S) false := by
    simp only [victims_threshold, Bool.false_eq_true, ite_false, hS]; omega
  have hsome : chance (commonLaw δ) (fun b => 1 ≤ victims (thresholdVictims S) b) = 1 := by
    simp [chance, commonLaw, Meas.expect_add, Meas.expect_smul, htrue, hfalse]
  exact ⟨commonLaw_isProb hδ0 hδ1, hc.2, hc.1, hsome⟩
end Sharpness
end
end SafeAgents.Events.FleetMany

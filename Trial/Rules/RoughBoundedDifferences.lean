import Trial.Rules.RoughRangeVariance
import Trial.Rules.RoughSharpVariance

/-!
# The sharp bounded-differences variance bound for independent finite draws

The proof conditions on one coordinate at a time.  Conditional on that coordinate,
the induction hypothesis applies to the remaining coordinates.  The conditional
means form a one-coordinate random variable whose range is bounded by the
coordinate influence, so Popoviciu's inequality supplies the final term.
-/

namespace SafeAgents.Events.BlockProduct

open SafeAgents SafeAgents.Constrained Finset
open SafeAgents.Events.RangeBounds

variable {J Ξ : Type} [Fintype J] [DecidableEq J]

/-- `f` depends only on coordinates in `s`. -/
def UsesOnly (f : (J → Ξ) → ℝ) (s : Finset J) : Prop :=
  ∀ θ θ', (∀ j ∈ s, θ j = θ' j) → f θ = f θ'

/-- Fixing a coordinate in an inserted position leaves a function of the other
coordinates only. -/
theorem usesOnly_update_insert {f : (J → Ξ) → ℝ} {s : Finset J} {i : J}
    (hi : i ∉ s) (hf : UsesOnly f (insert i s)) (x : Ξ) :
    UsesOnly (fun θ => f (Function.update θ i x)) s := by
  intro θ θ' hθ
  apply hf
  intro j hj
  rw [Finset.mem_insert] at hj
  rcases hj with hji | hj
  · subst j
    simp
  · have hji : j ≠ i := fun h => hi (h ▸ hj)
    rw [Function.update_of_ne hji, Function.update_of_ne hji]
    exact hθ j hj

/-- subtraction commutes with the finite product expectation. -/
theorem drawMean_sub {t : J → Finset Ξ} {w : J → Ξ → ℝ}
    (F G : (J → Ξ) → ℝ) :
    drawMean t w (fun θ => F θ - G θ) = drawMean t w F - drawMean t w G := by
  unfold drawMean
  rw [← Finset.sum_sub_distrib]
  exact sum_congr rfl fun θ _ => by ring

/-- Coordinate influences are nonnegative (compare a draw with itself). -/
theorem coordinateInfluence_nonneg {t : J → Finset Ξ} {w : J → Ξ → ℝ}
    (hw : w ∈ lawsOf t) {f : (J → Ξ) → ℝ} {c : J → ℝ}
    (hInf : CoordinateInfluence f c) (j : J) : 0 ≤ c j := by
  obtain ⟨θ, hθ⟩ := laws_nonempty (joint_mem hw)
  have h := hInf j θ θ (fun _ _ => rfl)
  simpa using h

/-- Fixing one coordinate preserves all the coordinate influence bounds. -/
theorem coordinateInfluence_update {f : (J → Ξ) → ℝ} {c : J → ℝ}
    (hInf : CoordinateInfluence f c) (hc : ∀ j, 0 ≤ c j) (i : J) (x : Ξ) :
    CoordinateInfluence (fun θ => f (Function.update θ i x)) c := by
  intro j θ θ' hθ
  by_cases hji : j = i
  · subst j
    have heq : Function.update θ i x = Function.update θ' i x := by
      funext k
      by_cases hki : k = i
      · subst k
        simp
      · rw [Function.update_of_ne hki, Function.update_of_ne hki]
        exact hθ k hki
    change |f (Function.update θ i x) - f (Function.update θ' i x)| ≤ c i
    rw [heq]
    simpa using hc i
  · apply hInf j
    intro k hkj
    by_cases hki : k = i
    · subst k
      simp
    · rw [Function.update_of_ne hki, Function.update_of_ne hki]
      exact hθ k hkj

variable {Ξ' : Type}

/-- A finite one-coordinate law as a finitely supported measure. -/
noncomputable def axisLaw (u : Finset Ξ') (w : Ξ' → ℝ)
    (hw : w ∈ lawsOn u.toList) : Meas ℝ Ξ' :=
  Finsupp.onFinset u w fun x hx => by
    by_contra hπ
    exact hx (hw.2.1 x (by simpa using hπ))

/-- Expectation under `axisLaw` is the weighted finite sum. -/
theorem expect_axisLaw {u : Finset Ξ'} {w : Ξ' → ℝ}
    (hw : w ∈ lawsOn u.toList) (f : Ξ' → ℝ) :
    Meas.expect (axisLaw u w hw) f = ∑ x ∈ u, w x * f x := by
  classical
  unfold Meas.expect axisLaw
  rw [Finsupp.sum_onFinset]
  · simp only [smul_eq_mul]
  · intro x _
    simp

/-- `axisLaw` is a probability law. -/
theorem axisLaw_isProb {u : Finset Ξ'} {w : Ξ' → ℝ}
    (hw : w ∈ lawsOn u.toList) : Meas.IsProb (axisLaw u w hw) := by
  constructor
  · intro x
    rw [axisLaw, Finsupp.onFinset_apply]
    exact hw.1 x
  · rw [Meas.mass_eq_expect, expect_axisLaw hw]
    simpa using laws_sum hw

/-- Popoviciu's bound for an explicit finite weighted sum. -/
theorem weighted_variance_le_range {u : Finset Ξ'} {w : Ξ' → ℝ}
    (hw : w ∈ lawsOn u.toList) {f : Ξ' → ℝ} {lo hi : ℝ}
    (hlo : ∀ x ∈ u, lo ≤ f x) (hhi : ∀ x ∈ u, f x ≤ hi) :
    ∑ x ∈ u, w x * (f x - ∑ y ∈ u, w y * f y) ^ 2 ≤ (hi - lo) ^ 2 / 4 := by
  have h := expect_variance_le_range (axisLaw_isProb hw) (f := f) (lo := lo) (hi := hi)
    (fun x hx => hlo x (Finsupp.support_onFinset_subset hx))
    (fun x hx => hhi x (Finsupp.support_onFinset_subset hx))
  simpa only [expect_axisLaw hw, smul_eq_mul] using h

/-- A pairwise range bound gives the one-coordinate variance bound `c² / 4`. -/
theorem weighted_variance_le_of_pairwise {u : Finset Ξ'} {w : Ξ' → ℝ}
    (hw : w ∈ lawsOn u.toList) {f : Ξ' → ℝ} {c : ℝ}
    (hpair : ∀ x ∈ u, ∀ y ∈ u, |f x - f y| ≤ c) :
    ∑ x ∈ u, w x * (f x - ∑ y ∈ u, w y * f y) ^ 2 ≤ c ^ 2 / 4 := by
  obtain ⟨xmin, hxmin, hmin⟩ := u.exists_min_image f (laws_nonempty hw)
  obtain ⟨xmax, hxmax, hmax⟩ := u.exists_max_image f (laws_nonempty hw)
  refine (weighted_variance_le_range hw (lo := f xmin) (hi := f xmax)
    (fun x hx => hmin x hx) (fun x hx => hmax x hx)).trans ?_
  have hd := hpair xmax hxmax xmin hxmin
  have hsq : (f xmax - f xmin) ^ 2 ≤ c ^ 2 :=
    sq_le_sq' (abs_le.mp hd).1 (abs_le.mp hd).2
  linarith

variable {t : J → Finset Ξ} {w : J → Ξ → ℝ}

/-- **Independent bounded differences, by induction on the coordinates used.**
If `f` uses only coordinates in `s` and changing coordinate `j` changes it by at
most `c j`, its variance is at most `(1 / 4) * ∑ j ∈ s, c j ^ 2`. -/
theorem drawMean_variance_le_sum_sq_of_usesOnly [DecidableEq Ξ]
    (hw : w ∈ lawsOf t) (s : Finset J) :
    ∀ (f : (J → Ξ) → ℝ) (c : J → ℝ), UsesOnly f s → CoordinateInfluence f c →
      drawMean t w (fun θ => (f θ - drawMean t w f) ^ 2) ≤
        (1 / 4 : ℝ) * ∑ j ∈ s, c j ^ 2 := by
  induction s using Finset.induction_on with
  | empty =>
      intro f c hf hInf
      obtain ⟨θ₀, hθ₀⟩ := laws_nonempty (joint_mem hw)
      have hconst : ∀ θ ∈ Fintype.piFinset t, f θ = f θ₀ := by
        intro θ hθ
        exact hf θ θ₀ (by simp)
      have hmean : drawMean t w f = f θ₀ := by
        rw [drawMean_congr hconst]
        exact drawMean_const hw _
      have hzero : drawMean t w (fun θ => (f θ - drawMean t w f) ^ 2) = 0 := by
        calc
          _ = drawMean t w (fun _ => 0) := by
            apply drawMean_congr
            intro θ hθ
            rw [hconst θ hθ, hmean]
            ring
          _ = 0 := drawMean_const hw 0
      rw [hzero]
      simp
  | @insert i s hi ih =>
      intro f c hf hInf
      obtain ⟨θ₀, hθ₀⟩ := laws_nonempty (joint_mem hw)
      have hc : ∀ j, 0 ≤ c j := by
        intro j
        have h := hInf j θ₀ θ₀ (fun _ _ => rfl)
        simpa using h
      let F : Ξ → (J → Ξ) → ℝ := fun x θ => f (Function.update θ i x)
      let m : Ξ → ℝ := fun x => drawMean t w (F x)
      let μ : ℝ := drawMean t w f
      let A : ℝ := (1 / 4 : ℝ) * ∑ j ∈ s, c j ^ 2
      have hμ : μ = ∑ x ∈ t i, w i x * m x := by
        simpa only [μ, m, F] using drawMean_split hw i f
      have hsplit : drawMean t w (fun θ => (f θ - μ) ^ 2) =
          ∑ x ∈ t i, w i x * drawMean t w (fun θ => (F x θ - μ) ^ 2) := by
        simpa only [F] using drawMean_split hw i (fun θ => (f θ - μ) ^ 2)
      have hFuses (x : Ξ) : UsesOnly (F x) s := by
        intro θ θ' hθ
        dsimp [F]
        apply hf
        intro j hj
        rw [Finset.mem_insert] at hj
        rcases hj with hji | hj
        · subst j
          simp
        · have hji : j ≠ i := fun h => hi (h ▸ hj)
          rw [Function.update_of_ne hji, Function.update_of_ne hji]
          exact hθ j hj
      have hFinf (x : Ξ) : CoordinateInfluence (F x) c := by
        intro j θ θ' hθ
        by_cases hji : j = i
        · subst j
          have heq : Function.update θ i x = Function.update θ' i x := by
            funext k
            by_cases hki : k = i
            · subst k
              simp
            · rw [Function.update_of_ne hki, Function.update_of_ne hki]
              exact hθ k hki
          dsimp [F]
          rw [heq]
          simpa using hc i
        · dsimp [F]
          apply hInf j
          intro k hkj
          by_cases hki : k = i
          · subst k
            simp
          · rw [Function.update_of_ne hki, Function.update_of_ne hki]
            exact hθ k hkj
      have hcond (x : Ξ) : drawMean t w (fun θ => (F x θ - m x) ^ 2) ≤ A := by
        dsimp [A, m]
        exact ih (F x) c (hFuses x) (hFinf x)
      have hmean_sub (x : Ξ) : drawMean t w (fun θ => F x θ - m x) = 0 := by
        rw [drawMean_sub, drawMean_const hw]
        dsimp [m]
        exact sub_self _
      have hdecomp (x : Ξ) : drawMean t w (fun θ => (F x θ - μ) ^ 2) =
          drawMean t w (fun θ => (F x θ - m x) ^ 2) + (m x - μ) ^ 2 := by
        have hfun : (fun θ => (F x θ - μ) ^ 2) =
            (fun θ => (F x θ - m x) ^ 2 +
              (2 * (m x - μ)) * (F x θ - m x) + (m x - μ) ^ 2) := by
          funext θ
          ring
        rw [hfun, drawMean_add, drawMean_add, drawMean_mul, drawMean_const hw, hmean_sub]
        ring
      have hmpair : ∀ x ∈ t i, ∀ y ∈ t i, |m x - m y| ≤ c i := by
        intro x hx y hy
        have hpoint : ∀ θ ∈ Fintype.piFinset t, |F x θ - F y θ| ≤ c i := by
          intro θ hθ
          dsimp [F]
          apply hInf i
          intro k hki
          rw [Function.update_of_ne hki, Function.update_of_ne hki]
        have hlo : drawMean t w (fun _ => -c i) ≤
            drawMean t w (fun θ => F x θ - F y θ) := by
          apply drawMean_mono hw
          intro θ hθ
          exact (abs_le.mp (hpoint θ hθ)).1
        have hhi : drawMean t w (fun θ => F x θ - F y θ) ≤
            drawMean t w (fun _ => c i) := by
          apply drawMean_mono hw
          intro θ hθ
          exact (abs_le.mp (hpoint θ hθ)).2
        have hsub : drawMean t w (fun θ => F x θ - F y θ) = m x - m y := by
          rw [drawMean_sub]
        rw [drawMean_const hw, hsub] at hlo
        rw [drawMean_const hw, hsub] at hhi
        exact abs_le.mpr ⟨hlo, hhi⟩
      have hmvar : ∑ x ∈ t i, w i x * (m x - μ) ^ 2 ≤ c i ^ 2 / 4 := by
        have h := weighted_variance_le_of_pairwise (hw i) (f := m) (c := c i) hmpair
        rwa [← hμ] at h
      change drawMean t w (fun θ => (f θ - μ) ^ 2) ≤
        (1 / 4 : ℝ) * ∑ j ∈ insert i s, c j ^ 2
      rw [hsplit]
      calc
        _ ≤ ∑ x ∈ t i, w i x * (A + (m x - μ) ^ 2) := by
          apply sum_le_sum
          intro x hx
          apply mul_le_mul_of_nonneg_left _ ((hw i).1 x)
          rw [hdecomp x]
          exact add_le_add (hcond x) (le_refl _)
        _ = ∑ x ∈ t i, (w i x * A + w i x * (m x - μ) ^ 2) := by
          apply sum_congr rfl
          intro x _
          ring
        _ = (∑ x ∈ t i, w i x * A) + ∑ x ∈ t i, w i x * (m x - μ) ^ 2 := by
          rw [Finset.sum_add_distrib]
        _ = (∑ x ∈ t i, w i x) * A + ∑ x ∈ t i, w i x * (m x - μ) ^ 2 := by
          rw [Finset.sum_mul]
        _ = A + ∑ x ∈ t i, w i x * (m x - μ) ^ 2 := by
          rw [laws_sum (hw i), one_mul]
        _ ≤ A + c i ^ 2 / 4 := add_le_add (le_refl A) hmvar
        _ = (1 / 4 : ℝ) * ∑ j ∈ insert i s, c j ^ 2 := by
          rw [Finset.sum_insert hi]
          dsimp [A]
          ring

/-- **Sharp Efron–Stein bounded-differences bound for finite independent draws.**
For arbitrary `f`, coordinate influences `c j` give variance at most
`(1 / 4) * ∑ j, c j ^ 2`. -/
theorem drawMean_variance_le_sum_sq [DecidableEq Ξ]
    (hw : w ∈ lawsOf t) {f : (J → Ξ) → ℝ} {c : J → ℝ}
    (hInf : CoordinateInfluence f c) :
    drawMean t w (fun θ => (f θ - drawMean t w f) ^ 2) ≤
      (1 / 4 : ℝ) * ∑ j, c j ^ 2 := by
  apply drawMean_variance_le_sum_sq_of_usesOnly hw Finset.univ f c _ hInf
  intro θ θ' hθ
  have heq : θ = θ' := funext fun j => hθ j (Finset.mem_univ j)
  rw [heq]

/-- **Rare-event consequence of the sharp independent bounded-differences bound.** -/
theorem drawMean_rare_le_sum_sq [DecidableEq Ξ]
    (hw : w ∈ lawsOf t) {f : (J → Ξ) → ℝ} {c : J → ℝ}
    (hInf : CoordinateInfluence f c) {a : ℝ} (ha : 0 < a) :
    drawMean t w (fun θ => if drawMean t w f + a ≤ f θ then 1 else 0) ≤
      ((1 / 4 : ℝ) * ∑ j, c j ^ 2) / a ^ 2 := by
  have hsquare := drawMean_variance_le_sum_sq hw hInf
  have hpoint : drawMean t w (fun θ => if drawMean t w f + a ≤ f θ then 1 else 0) ≤
      drawMean t w fun θ => (a ^ 2)⁻¹ * (f θ - drawMean t w f) ^ 2 := by
    refine drawMean_mono hw fun θ _ => ?_
    split_ifs with hθ
    · rw [← div_eq_inv_mul, one_le_div (by positivity)]
      exact pow_le_pow_left₀ ha.le (by linarith) 2
    · positivity
  rw [drawMean_mul] at hpoint
  refine hpoint.trans ?_
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hsquare (by positivity)

end SafeAgents.Events.BlockProduct


/-!
# Errors shared within independent blocks

A block draw `θ : β → Ξ` induces the part draw `j ↦ θ (block j)`.  Blocks are
independent, while all parts in one block share exactly the same error.  The
bounds below are stated both for arbitrary block influences and for a uniform
part influence with bounded block sizes.
-/

namespace SafeAgents.Events.BlockCorrelation

open SafeAgents SafeAgents.Constrained Finset
open SafeAgents.Events.RangeBounds
open SafeAgents.Events.BlockProduct
open SafeAgents.Events.BoundedDifferencesSharpness

variable {J β Ξ : Type} [Fintype J] [DecidableEq J] [Fintype β] [DecidableEq β]

/-- The part errors induced by one independent error per block. -/
def induced (block : J → β) (θ : β → Ξ) : J → Ξ :=
  fun j => θ (block j)

/-- Expectation under the induced block-correlated law on part draws. -/
def blockDrawMean (t : β → Finset Ξ) (w : β → Ξ → ℝ) (block : J → β)
    (F : (J → Ξ) → ℝ) : ℝ :=
  drawMean t w (fun θ => F (induced block θ))

/-- The induced law as a finitely supported measure: the image of the
independent block-product law under `induced block`. -/
noncomputable def inducedLaw (t : β → Finset Ξ) (w : β → Ξ → ℝ)
    (hw : w ∈ lawsOf t) (block : J → β) : Meas ℝ (J → Ξ) :=
  Meas.map (induced block) (drawLaw t w hw)

/-- The induced block law is a probability law. -/
theorem inducedLaw_isProb {t : β → Finset Ξ} {w : β → Ξ → ℝ}
    (hw : w ∈ lawsOf t) (block : J → β) :
    Meas.IsProb (inducedLaw t w hw block) :=
  (drawLaw_isProb hw).map _

/-- The measure and `blockDrawMean` representations of the induced law agree. -/
theorem expect_inducedLaw {t : β → Finset Ξ} {w : β → Ξ → ℝ}
    (hw : w ∈ lawsOf t) (block : J → β) (F : (J → Ξ) → ℝ) :
    Meas.expect (inducedLaw t w hw block) F = blockDrawMean t w block F := by
  rw [inducedLaw, Meas.expect_map, expect_drawLaw hw]
  rfl

variable {t : β → Finset Ξ} {w : β → Ξ → ℝ}

/-- **Variance bound for an arbitrary function of block-correlated part errors.**
The influence hypothesis is on the independent block coordinates. -/
theorem blockDrawMean_variance_le_sum_sq [DecidableEq Ξ]
    (hw : w ∈ lawsOf t) (block : J → β) {F : (J → Ξ) → ℝ} {c : β → ℝ}
    (hInf : CoordinateInfluence (fun θ => F (induced block θ)) c) :
    blockDrawMean t w block (fun η => (F η - blockDrawMean t w block F) ^ 2) ≤
      (1 / 4 : ℝ) * ∑ b, c b ^ 2 := by
  simpa only [blockDrawMean] using
    (BlockProduct.drawMean_variance_le_sum_sq hw (f := fun θ => F (induced block θ)) hInf)

/-- **Rare-event bound for an arbitrary function of block-correlated part errors.** -/
theorem blockDrawMean_rare_le_sum_sq [DecidableEq Ξ]
    (hw : w ∈ lawsOf t) (block : J → β) {F : (J → Ξ) → ℝ} {c : β → ℝ}
    (hInf : CoordinateInfluence (fun θ => F (induced block θ)) c)
    {a : ℝ} (ha : 0 < a) :
    blockDrawMean t w block
        (fun η => if blockDrawMean t w block F + a ≤ F η then 1 else 0) ≤
      ((1 / 4 : ℝ) * ∑ b, c b ^ 2) / a ^ 2 := by
  unfold blockDrawMean
  exact BlockProduct.drawMean_rare_le_sum_sq (J := β) hw
    (f := fun θ => F (induced block θ)) hInf ha

/-- The number of parts in block `b`. -/
def blockSize (block : J → β) (b : β) : ℕ :=
  (Finset.univ.filter fun j => block j = b).card

/-- The block sizes add up to the number of parts; empty blocks contribute zero. -/
theorem sum_blockSize (block : J → β) :
    ∑ b, blockSize block b = Fintype.card J := by
  classical
  symm
  simpa only [blockSize, Finset.card_univ, Finset.sum_const, nsmul_eq_mul, mul_one] using
    (Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset J)) (t := (Finset.univ : Finset β)) (f := block)
      (by intro j hj; exact Finset.mem_univ _))

/-- Every block has at most as many parts as there are parts altogether. -/
theorem blockSize_le_card (block : J → β) (b : β) :
    blockSize block b ≤ Fintype.card J := by
  simpa only [blockSize, Finset.card_univ] using
    (Finset.card_filter_le (Finset.univ : Finset J) (fun j => block j = b))

/-- A uniform part influence gives the block influence `blockSize b * c`:
only the parts in that block change, and the replacement path telescopes. -/
theorem coordinateInfluence_induced_of_part {F : (J → Ξ) → ℝ} {c : ℝ}
    (hInf : CoordinateInfluence F (fun _ => c)) (block : J → β) :
    CoordinateInfluence (fun θ => F (induced block θ))
      (fun b => (blockSize block b : ℝ) * c) := by
  classical
  intro b θ θ' hθ
  let s : Finset J := Finset.univ.filter fun j => block j = b
  have hchange : changeCoords s (induced block θ) (induced block θ') = induced block θ' := by
    funext j
    by_cases hj : block j = b
    · simp [changeCoords, s, hj]
    · simp [changeCoords, s, hj, induced, hθ (block j) hj]
  calc
    |F (induced block θ) - F (induced block θ')| =
        |F (induced block θ') - F (induced block θ)| := abs_sub_comm _ _
    _ = |F (changeCoords s (induced block θ) (induced block θ')) - F (induced block θ)| := by
      rw [hchange]
    _ ≤ ∑ _j ∈ s, c := abs_changeCoords_sub_le hInf _ _ s
    _ = (blockSize block b : ℝ) * c := by
      simp [s, blockSize, nsmul_eq_mul]

/-- The sum of squared block influences is at most `n * B * c²` when every
block has at most `B` parts. -/
theorem block_influence_sum_le (block : J → β) {B : ℕ} {c : ℝ}
    (hB : ∀ b, blockSize block b ≤ B) :
    (1 / 4 : ℝ) * ∑ b, ((blockSize block b : ℝ) * c) ^ 2 ≤
      (Fintype.card J : ℝ) * (B : ℝ) * c ^ 2 / 4 := by
  have hsumR : ∑ b, (blockSize block b : ℝ) = (Fintype.card J : ℝ) := by
    exact_mod_cast sum_blockSize block
  have hsq : ∑ b, (blockSize block b : ℝ) ^ 2 ≤
      (Fintype.card J : ℝ) * (B : ℝ) := by
    calc
      _ ≤ ∑ b, (B : ℝ) * (blockSize block b : ℝ) := by
        apply sum_le_sum
        intro b _
        have hb : (blockSize block b : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB b
        have hn : 0 ≤ (blockSize block b : ℝ) := by positivity
        nlinarith
      _ = (B : ℝ) * ∑ b, (blockSize block b : ℝ) := by rw [Finset.mul_sum]
      _ = (Fintype.card J : ℝ) * (B : ℝ) := by rw [hsumR]; ring
  have hsum : ∑ b, ((blockSize block b : ℝ) * c) ^ 2 =
      (∑ b, (blockSize block b : ℝ) ^ 2) * c ^ 2 := by
    rw [Finset.sum_mul]
    apply sum_congr rfl
    intro b _
    ring
  rw [hsum]
  have hmul := mul_le_mul_of_nonneg_right hsq (sq_nonneg c)
  linarith

/-- **Uniform part influence and block size at most `B` give `n * B * c² / 4`.** -/
theorem blockDrawMean_variance_le_card_mul [DecidableEq Ξ]
    (hw : w ∈ lawsOf t) (block : J → β) {F : (J → Ξ) → ℝ} {c : ℝ} {B : ℕ}
    (hInf : CoordinateInfluence F (fun _ => c)) (hB : ∀ b, blockSize block b ≤ B) :
    blockDrawMean t w block (fun η => (F η - blockDrawMean t w block F) ^ 2) ≤
      (Fintype.card J : ℝ) * (B : ℝ) * c ^ 2 / 4 := by
  refine (blockDrawMean_variance_le_sum_sq hw block
    (coordinateInfluence_induced_of_part hInf block)).trans ?_
  exact block_influence_sum_le block hB

/-- **Rare-event form of the `n * B * c² / 4` block bound.** -/
theorem blockDrawMean_rare_le_card_mul [DecidableEq Ξ]
    (hw : w ∈ lawsOf t) (block : J → β) {F : (J → Ξ) → ℝ} {c : ℝ} {B : ℕ}
    (hInf : CoordinateInfluence F (fun _ => c)) (hB : ∀ b, blockSize block b ≤ B)
    {a : ℝ} (ha : 0 < a) :
    blockDrawMean t w block
        (fun η => if blockDrawMean t w block F + a ≤ F η then 1 else 0) ≤
      ((Fintype.card J : ℝ) * (B : ℝ) * c ^ 2 / 4) / a ^ 2 := by
  refine (blockDrawMean_rare_le_sum_sq hw block
    (coordinateInfluence_induced_of_part hInf block) ha).trans ?_
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (block_influence_sum_le block hB) (by positivity)

/-- **Singleton-block endpoint.**  If every block has at most one part, the
bound is the independent-product order `n * c²`, with the sharp factor `1 / 4`. -/
theorem blockDrawMean_variance_le_of_blockSize_le_one [DecidableEq Ξ]
    (hw : w ∈ lawsOf t) (block : J → β) {F : (J → Ξ) → ℝ} {c : ℝ}
    (hInf : CoordinateInfluence F (fun _ => c)) (hB : ∀ b, blockSize block b ≤ 1) :
    blockDrawMean t w block (fun η => (F η - blockDrawMean t w block F) ^ 2) ≤
      (Fintype.card J : ℝ) * c ^ 2 / 4 := by
  simpa using blockDrawMean_variance_le_card_mul hw block hInf hB

/-- **Singleton-block rare-event endpoint.** -/
theorem blockDrawMean_rare_le_of_blockSize_le_one [DecidableEq Ξ]
    (hw : w ∈ lawsOf t) (block : J → β) {F : (J → Ξ) → ℝ} {c : ℝ}
    (hInf : CoordinateInfluence F (fun _ => c)) (hB : ∀ b, blockSize block b ≤ 1)
    {a : ℝ} (ha : 0 < a) :
    blockDrawMean t w block
        (fun η => if blockDrawMean t w block F + a ≤ F η then 1 else 0) ≤
      ((Fintype.card J : ℝ) * c ^ 2 / 4) / a ^ 2 := by
  simpa using blockDrawMean_rare_le_card_mul hw block hInf hB ha

/-- **One-block/fully-correlated endpoint.**  Taking `B = n` gives the common
shock order `n² * c² / 4`; this applies in particular when all parts share one
block. -/
theorem blockDrawMean_variance_le_fully_correlated [DecidableEq Ξ]
    (hw : w ∈ lawsOf t) (block : J → β) {F : (J → Ξ) → ℝ} {c : ℝ}
    (hInf : CoordinateInfluence F (fun _ => c)) :
    blockDrawMean t w block (fun η => (F η - blockDrawMean t w block F) ^ 2) ≤
      (Fintype.card J : ℝ) ^ 2 * c ^ 2 / 4 := by
  have h := blockDrawMean_variance_le_card_mul (B := Fintype.card J)
    hw block hInf (blockSize_le_card block)
  convert h using 1 <;> ring

/-- **Rare-event form of the fully correlated endpoint.** -/
theorem blockDrawMean_rare_le_fully_correlated [DecidableEq Ξ]
    (hw : w ∈ lawsOf t) (block : J → β) {F : (J → Ξ) → ℝ} {c : ℝ}
    (hInf : CoordinateInfluence F (fun _ => c)) {a : ℝ} (ha : 0 < a) :
    blockDrawMean t w block
        (fun η => if blockDrawMean t w block F + a ≤ F η then 1 else 0) ≤
      ((Fintype.card J : ℝ) ^ 2 * c ^ 2 / 4) / a ^ 2 := by
  have h := blockDrawMean_rare_le_card_mul (B := Fintype.card J)
    hw block hInf (blockSize_le_card block) ha
  convert h using 1 <;> ring

end SafeAgents.Events.BlockCorrelation

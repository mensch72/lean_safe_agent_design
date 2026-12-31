import Trial.Power.UncertainLook

/-!
# Looks and losses with observation-dependent post-act values

`Uncertain.look_never_pays` takes the post-act powers `I'` to be independent of the
observation.  This file proves the scalar `levelP` form in which the post-act value may
depend on both the model and the observation.  Zero-probability observations are included.
-/

namespace SafeAgents

open Finset WholeLow WholeAgg

namespace Uncertain

variable {M O : Type} [Fintype M] [Fintype O]

private theorem one_sum_pos {q : M → ℝ} (hq : IsLaw q) : 0 < ∑ m, q m := by
  rw [hq.2]
  exact one_pos

private theorem exists_pos_of_law {ι : Type} [Fintype ι] {l : ι → ℝ} (hl : IsLaw l) :
    ∃ o, 0 < l o := by
  have hpos : 0 < ∑ o, l o := by
    rw [hl.2]
    exact zero_lt_one
  obtain ⟨o, -, ho⟩ := exists_lt_of_sum_lt (s := (univ : Finset ι))
    (f := fun _ => (0 : ℝ)) (g := l) (by simpa using hpos)
  exact ⟨o, ho⟩

/-- The probability of an observation times the post-observation `levelP` lack is the
corresponding part of the prior mean.  This also holds when the observation has probability
zero, where `beliefAfter` is the all-zero function. -/
theorem seen_lowOf_levelP_after {η : ℝ} (hη : η ≠ 0) {p : M → ℝ} (hp : IsLaw p)
    {l : M → O → ℝ} (hl : ∀ m, IsLaw (l m)) (f' : M → O → ℝ) (o : O) :
    seenChance p l o * lowOf η (levelP η (beliefAfter p l o) (fun m => f' m o)) =
      ∑ m, p m * l m o * lowOf η (f' m o) := by
  by_cases h0 : seenChance p l o = 0
  · rw [h0, zero_mul]
    have e := seen_mul_after hp.1 (fun m o => (hl m).1 o)
      (fun m => lowOf η (f' m o)) o
    rw [h0, zero_mul] at e
    exact e
  · have hq := beliefAfter_law hp.1 (fun m o => (hl m).1 o) h0
    rw [lowOf_levelP hη hq.1 (one_sum_pos hq),
      seen_mul_after hp.1 (fun m o => (hl m).1 o)]

/-- **A look does not make up for an observation-dependent loss.**  If every post-act value
`f' m o` is at most the pre-act value `f m`, the prior `levelP` lack is at most the mean of
the post-act, post-look lacks. -/
theorem levelP_look_never_pays {η : ℝ} (hη : 0 < η) {p : M → ℝ} (hp : IsLaw p)
    {l : M → O → ℝ} (hl : ∀ m, IsLaw (l m)) (f : M → ℝ) (f' : M → O → ℝ)
    (h : ∀ m o, f' m o ≤ f m) :
    lowOf η (levelP η p f) ≤
      ∑ o, seenChance p l o *
        lowOf η (levelP η (beliefAfter p l o) (fun m => f' m o)) := by
  calc
    lowOf η (levelP η p f) = ∑ m, p m * lowOf η (f m) :=
      lowOf_levelP hη.ne' hp.1 (one_sum_pos hp) f
    _ = ∑ m, ∑ o, p m * l m o * lowOf η (f m) := by
      apply sum_congr rfl
      intro m _
      calc
        p m * lowOf η (f m) = p m * lowOf η (f m) * ∑ o, l m o := by
          rw [(hl m).2, mul_one]
        _ = ∑ o, p m * l m o * lowOf η (f m) := by
          rw [Finset.mul_sum]
          exact sum_congr rfl fun o _ => by ring
    _ ≤ ∑ m, ∑ o, p m * l m o * lowOf η (f' m o) := by
      apply sum_le_sum
      intro m _
      apply sum_le_sum
      intro o _
      exact mul_le_mul_of_nonneg_left (low_of_le hη (h m o))
        (mul_nonneg (hp.1 m) ((hl m).1 o))
    _ = ∑ o, seenChance p l o *
        lowOf η (levelP η (beliefAfter p l o) (fun m => f' m o)) := by
      rw [sum_comm]
      exact sum_congr rfl fun o _ => (seen_lowOf_levelP_after hη.ne' hp hl f' o).symm

/-- **Strict form.**  A strict loss in a model and observation of positive probability makes
the prior lack strictly smaller than the mean post-act, post-look lack. -/
theorem levelP_look_never_pays_strict {η : ℝ} (hη : 0 < η) {p : M → ℝ} (hp : IsLaw p)
    {l : M → O → ℝ} (hl : ∀ m, IsLaw (l m)) (f : M → ℝ) (f' : M → O → ℝ)
    (h : ∀ m o, f' m o ≤ f m) {m : M} (hm : 0 < p m) {o : O} (ho : 0 < l m o)
    (h' : f' m o < f m) :
    lowOf η (levelP η p f) <
      ∑ o, seenChance p l o *
        lowOf η (levelP η (beliefAfter p l o) (fun m => f' m o)) := by
  calc
    lowOf η (levelP η p f) = ∑ m, p m * lowOf η (f m) :=
      lowOf_levelP hη.ne' hp.1 (one_sum_pos hp) f
    _ = ∑ m, ∑ o, p m * l m o * lowOf η (f m) := by
      apply sum_congr rfl
      intro k _
      calc
        p k * lowOf η (f k) = p k * lowOf η (f k) * ∑ j, l k j := by
          rw [(hl k).2, mul_one]
        _ = ∑ j, p k * l k j * lowOf η (f k) := by
          rw [Finset.mul_sum]
          exact sum_congr rfl fun j _ => by ring
    _ < ∑ m, ∑ o, p m * l m o * lowOf η (f' m o) := by
      apply sum_lt_sum
      · intro k _
        apply sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_left (low_of_le hη (h k j))
          (mul_nonneg (hp.1 k) ((hl k).1 j))
      · refine ⟨m, mem_univ m, ?_⟩
        apply sum_lt_sum
        · intro j _
          exact mul_le_mul_of_nonneg_left (low_of_le hη (h m j))
            (mul_nonneg (hp.1 m) ((hl m).1 j))
        · refine ⟨o, mem_univ o, ?_⟩
          exact mul_lt_mul_of_pos_left ((lowOf_lt_iff hη).2 h') (mul_pos hm ho)
    _ = ∑ o, seenChance p l o *
        lowOf η (levelP η (beliefAfter p l o) (fun m => f' m o)) := by
      rw [sum_comm]
      exact sum_congr rfl fun j _ => (seen_lowOf_levelP_after hη.ne' hp hl f' j).symm

section FixedPostValue

variable {H : Type} [Fintype H]

/-- **Models-last form with observation-dependent post-act powers.**  At each observation
`o`, the posterior aggregates the powers `fun m => I' m o`. -/
theorem modelsLast_look_never_pays {lam ξ : ℝ} (hlam : 0 < lam) {w : H → ℝ} {p : M → ℝ}
    (hp : IsLaw p) {l : M → O → ℝ} (hl : ∀ m, IsLaw (l m))
    (I : M → H → ℝ) (I' : M → O → H → ℝ)
    (h : ∀ m o, levelP ξ w (I' m o) ≤ levelP ξ w (I m)) :
    lowOf lam (modelsLast lam ξ w M p I) ≤
      ∑ o, seenChance p l o * lowOf lam
        (modelsLast lam ξ w M (beliefAfter p l o) (fun m => I' m o)) := by
  simpa only [modelsLast] using
    (levelP_look_never_pays (M := M) (O := O) hlam hp hl
      (fun m => levelP ξ w (I m)) (fun m o => levelP ξ w (I' m o)) h)

/-- Strict models-last form with observation-dependent post-act powers. -/
theorem modelsLast_look_never_pays_strict {lam ξ : ℝ} (hlam : 0 < lam) {w : H → ℝ}
    {p : M → ℝ} (hp : IsLaw p) {l : M → O → ℝ} (hl : ∀ m, IsLaw (l m))
    (I : M → H → ℝ) (I' : M → O → H → ℝ)
    (h : ∀ m o, levelP ξ w (I' m o) ≤ levelP ξ w (I m)) {m : M} (hm : 0 < p m)
    {o : O} (ho : 0 < l m o) (h' : levelP ξ w (I' m o) < levelP ξ w (I m)) :
    lowOf lam (modelsLast lam ξ w M p I) <
      ∑ j, seenChance p l j * lowOf lam
        (modelsLast lam ξ w M (beliefAfter p l j) (fun k => I' k j)) := by
  simpa only [modelsLast] using
    (levelP_look_never_pays_strict (M := M) (O := O) hlam hp hl
      (fun k => levelP ξ w (I k)) (fun k j => levelP ξ w (I' k j)) h
      (m := m) hm (o := o) ho h')

/-- The observation-dependent theorem recovers `look_never_pays` when the post-act powers do
not depend on the observation. -/
theorem look_never_pays_fixed {lam ξ : ℝ} (hlam : 0 < lam) {w : H → ℝ} {p : M → ℝ}
    (hp : IsLaw p) {l : M → O → ℝ} (hl : ∀ m, IsLaw (l m)) {I I' : M → H → ℝ}
    (h : ∀ m, levelP ξ w (I' m) ≤ levelP ξ w (I m)) :
    lowOf lam (modelsLast lam ξ w M p I) ≤
      ∑ o, seenChance p l o * lowOf lam (modelsLast lam ξ w M (beliefAfter p l o) I') := by
  simpa only [modelsLast] using
    (levelP_look_never_pays (M := M) (O := O) hlam hp hl
      (fun m => levelP ξ w (I m)) (fun m _ => levelP ξ w (I' m)) (fun m _ => h m))

/-- The strict observation-dependent theorem likewise recovers `look_never_pays_strict`.
A law has some observation of positive probability, so no extra positivity hypothesis is
needed in this fixed-post-value corollary. -/
theorem look_never_pays_strict_fixed {lam ξ : ℝ} (hlam : 0 < lam) {w : H → ℝ} {p : M → ℝ}
    (hp : IsLaw p) {l : M → O → ℝ} (hl : ∀ m, IsLaw (l m)) {I I' : M → H → ℝ}
    (h : ∀ m, levelP ξ w (I' m) ≤ levelP ξ w (I m)) {m : M} (hm : 0 < p m)
    (h' : levelP ξ w (I' m) < levelP ξ w (I m)) :
    lowOf lam (modelsLast lam ξ w M p I) <
      ∑ o, seenChance p l o * lowOf lam (modelsLast lam ξ w M (beliefAfter p l o) I') := by
  obtain ⟨o, ho⟩ := exists_pos_of_law (hl m)
  simpa only [modelsLast] using
    (levelP_look_never_pays_strict (M := M) (O := O) hlam hp hl
      (fun k => levelP ξ w (I k)) (fun k _ => levelP ξ w (I' k)) (fun k _ => h k)
      (m := m) hm (o := o) ho h')

end FixedPostValue

end Uncertain

end SafeAgents

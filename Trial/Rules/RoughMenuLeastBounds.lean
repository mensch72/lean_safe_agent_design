import Trial.Rules.RoughBothLeast
import Trial.Rules.RoughMenuMismatch

/-!
# Least rough bounds under menu mismatch

The recurrences for `ruleP` and `ruleL` are positively homogeneous in the two
error parameters.  Also, bounds valid for the larger class of `NearOtherActions`
pairs restrict to bounds valid for `Near` pairs.  Consequently the lower-bound
half of `bothBounds_iff` remains necessary after menu equality is dropped.
No upper bound for `NearOtherActions` is asserted here.
-/

namespace SafeAgents.Rough.MenuLeast

open Hierarchy Constrained

/-- The one-step probability shift scales linearly in both error arguments. -/
theorem shiftOf_scale (m : MetricPar) (ε e t : ℝ) :
    shiftOf m (t * ε) (t * e) = t * shiftOf m ε e := by
  unfold shiftOf
  ring

/-- Both least-bound recurrences are positively homogeneous in `(ε, ε₀)`. -/
theorem rule_scale (m : MetricPar) (ε ε₀ t : ℝ) (ht : 0 ≤ t) : ∀ n : ℕ,
    ruleP m (t * ε) (t * ε₀) n = t * ruleP m ε ε₀ n ∧
      ruleL m (t * ε) (t * ε₀) n = t * ruleL m ε ε₀ n
  | 0 => by constructor <;> rfl
  | n + 1 => by
    obtain ⟨hP, hL⟩ := rule_scale m ε ε₀ t ht n
    have hs : shiftOf m (t * ε) (t * ruleL m ε ε₀ n) =
        t * shiftOf m ε (ruleL m ε ε₀ n) := shiftOf_scale m ε _ t
    simp only [ruleP_succ, ruleL_succ]
    rw [hP, hL, hs]
    constructor
    · ring
    · rw [mul_add, mul_max_of_nonneg _ _ ht]
      congr 2 <;> ring

/-- The least power bound scales linearly in `(ε, ε₀)`. -/
theorem ruleP_scale (m : MetricPar) (ε ε₀ t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    ruleP m (t * ε) (t * ε₀) n = t * ruleP m ε ε₀ n :=
  (rule_scale m ε ε₀ t ht n).1

/-- The least long-term-level bound scales linearly in `(ε, ε₀)`. -/
theorem ruleL_scale (m : MetricPar) (ε ε₀ t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    ruleL m (t * ε) (t * ε₀) n = t * ruleL m ε ε₀ n :=
  (rule_scale m ε ε₀ t ht n).2

/-- The first power bound, with the rank-zero recurrences evaluated. -/
theorem ruleP_one (m : MetricPar) (ε ε₀ : ℝ) :
    ruleP m ε ε₀ 1 = ε₀ + ε + shiftOf m ε ε₀ := rfl

/-- The first long-term-level bound, with the rank-zero recurrences evaluated. -/
theorem ruleL_one (m : MetricPar) (ε ε₀ : ℝ) :
    ruleL m ε ε₀ 1 =
      max (ε₀ + ε + shiftOf m ε ε₀ * max 1 (1 / m.η))
        (ε₀ + shiftOf m ε ε₀ / m.η) + ε / m.η := rfl

/-- Both least bounds are monotone when the one-step and edge errors increase.
No nonnegativity of the original errors is needed. -/
theorem rule_mono_errors (m : MetricPar) {ε ε₀ δ δ₀ : ℝ}
    (hβ : 0 ≤ m.β) (hη : 0 < m.η) (hδ : 0 ≤ δ) (hδ₀ : 0 ≤ δ₀) : ∀ n : ℕ,
    ruleP m ε ε₀ n ≤ ruleP m (ε + δ) (ε₀ + δ₀) n ∧
      ruleL m ε ε₀ n ≤ ruleL m (ε + δ) (ε₀ + δ₀) n
  | 0 => by
    constructor <;> simp only [ruleP, ruleL, ruleBounds] <;> linarith
  | n + 1 => by
    obtain ⟨hP, hL⟩ := rule_mono_errors m hβ hη hδ hδ₀ n
    have hε : ε ≤ ε + δ := by linarith
    have hshift : shiftOf m ε (ruleL m ε ε₀ n) ≤
        shiftOf m (ε + δ) (ruleL m (ε + δ) (ε₀ + δ₀) n) := by
      unfold shiftOf
      apply mul_le_mul_of_nonneg_left _ two_pos.le
      apply mul_le_mul_of_nonneg_left _ hβ
      exact add_le_add hL (div_le_div_of_nonneg_right hε hη.le)
    simp only [ruleP_succ, ruleL_succ]
    constructor
    · exact add_le_add (add_le_add hP hε) hshift
    · apply add_le_add _ (div_le_div_of_nonneg_right hε hη.le)
      apply max_le_max
      · exact add_le_add (add_le_add hP hε)
          (mul_le_mul_of_nonneg_right hshift (zero_le_one.trans (le_max_left _ _)))
      · exact add_le_add hL (div_le_div_of_nonneg_right hshift hη.le)

/-- The guaranteed increment of the least power bound at each rank. -/
noncomputable def ruleStepFloor (m : MetricPar) (ε ε₀ : ℝ) : ℝ :=
  ε + shiftOf m ε ε₀

/-- The edge shift is nonnegative for nonnegative errors. -/
theorem shiftOf_edge_nonneg (m : MetricPar) {ε ε₀ : ℝ}
    (hβ : 0 ≤ m.β) (hη : 0 < m.η) (hε : 0 ≤ ε) (h0 : 0 ≤ ε₀) :
    0 ≤ shiftOf m ε ε₀ := by
  unfold shiftOf
  exact mul_nonneg two_pos.le (mul_nonneg hβ
    (add_nonneg h0 (div_nonneg hε hη.le)))

/-- The guaranteed rank increment is positive if either error is positive and `β > 0`. -/
theorem ruleStepFloor_pos (m : MetricPar) {ε ε₀ : ℝ}
    (hβ : 0 < m.β) (hη : 0 < m.η) (hε : 0 ≤ ε) (h0 : 0 ≤ ε₀)
    (hpos : 0 < ε ∨ 0 < ε₀) : 0 < ruleStepFloor m ε ε₀ := by
  have hs0 := shiftOf_edge_nonneg m hβ.le hη hε h0
  rcases hpos with hεpos | h0pos
  · exact add_pos_of_pos_of_nonneg hεpos hs0
  · have hsum : 0 < ε₀ + ε / m.η :=
      add_pos_of_pos_of_nonneg h0pos (div_nonneg hε hη.le)
    have hs : 0 < shiftOf m ε ε₀ := by
      unfold shiftOf
      exact mul_pos two_pos (mul_pos hβ hsum)
    exact add_pos_of_nonneg_of_pos hε hs

/-- An explicit linear-in-rank lower bound for the least power bound. -/
theorem ruleP_lower_linear (m : MetricPar) {ε ε₀ : ℝ}
    (hβ : 0 ≤ m.β) (hη : 0 < m.η) (hε : 0 ≤ ε) (h0 : 0 ≤ ε₀) (n : ℕ) :
    ε₀ + (n : ℝ) * ruleStepFloor m ε ε₀ ≤ ruleP m ε ε₀ n := by
  induction n with
  | zero => simp [ruleP, ruleBounds]
  | succ n ih =>
    have hL : ε₀ ≤ ruleL m ε ε₀ n := by
      have h := ruleL_mono (m := m) hβ hη hε h0 (Nat.zero_le n)
      simpa [ruleL, ruleBounds] using h
    have hs : shiftOf m ε ε₀ ≤ shiftOf m ε (ruleL m ε ε₀ n) := by
      unfold shiftOf
      apply mul_le_mul_of_nonneg_left _ two_pos.le
      apply mul_le_mul_of_nonneg_left _ hβ
      linarith
    calc
      ε₀ + ((n + 1 : ℕ) : ℝ) * ruleStepFloor m ε ε₀ =
          (ε₀ + (n : ℝ) * ruleStepFloor m ε ε₀) + ruleStepFloor m ε ε₀ := by
        push_cast
        ring
      _ ≤ ruleP m ε ε₀ n + (ε + shiftOf m ε (ruleL m ε ε₀ n)) :=
        add_le_add ih (add_le_add le_rfl hs)
      _ = ruleP m ε ε₀ (n + 1) := by
        rw [← add_assoc]
        exact (ruleP_succ m ε ε₀ n).symm

/-- An explicit linear-in-rank lower bound for the least long-term-level bound. -/
theorem ruleL_lower_linear (m : MetricPar) {ε ε₀ : ℝ}
    (hβ : 0 ≤ m.β) (hη : 0 < m.η) (hε : 0 ≤ ε) (h0 : 0 ≤ ε₀) (n : ℕ) :
    ε₀ + (n : ℝ) * (ruleStepFloor m ε ε₀ / m.η) ≤ ruleL m ε ε₀ n := by
  induction n with
  | zero => simp [ruleL, ruleBounds]
  | succ n ih =>
    have hL : ε₀ ≤ ruleL m ε ε₀ n := by
      have h := ruleL_mono (m := m) hβ hη hε h0 (Nat.zero_le n)
      simpa [ruleL, ruleBounds] using h
    have hs : shiftOf m ε ε₀ ≤ shiftOf m ε (ruleL m ε ε₀ n) := by
      unfold shiftOf
      apply mul_le_mul_of_nonneg_left _ two_pos.le
      apply mul_le_mul_of_nonneg_left _ hβ
      linarith
    calc
      ε₀ + ((n + 1 : ℕ) : ℝ) * (ruleStepFloor m ε ε₀ / m.η) =
          (ε₀ + (n : ℝ) * (ruleStepFloor m ε ε₀ / m.η)) +
            (ruleStepFloor m ε ε₀ / m.η) := by
        push_cast
        ring
      _ ≤ ruleL m ε ε₀ n + ruleStepFloor m ε ε₀ / m.η := add_le_add ih le_rfl
      _ = ruleL m ε ε₀ n + (ε / m.η + shiftOf m ε ε₀ / m.η) := by
        unfold ruleStepFloor
        ring
      _ ≤ ruleL m ε ε₀ n +
          (ε / m.η + shiftOf m ε (ruleL m ε ε₀ n) / m.η) := by
        exact add_le_add le_rfl (add_le_add le_rfl
          (div_le_div_of_nonneg_right hs hη.le))
      _ = (ruleL m ε ε₀ n + shiftOf m ε (ruleL m ε ε₀ n) / m.η) + ε / m.η := by
        ring
      _ ≤ max (ruleP m ε ε₀ n + ε +
            shiftOf m ε (ruleL m ε ε₀ n) * max 1 (1 / m.η))
          (ruleL m ε ε₀ n + shiftOf m ε (ruleL m ε ε₀ n) / m.η) + ε / m.η :=
        add_le_add (le_max_right _ _) le_rfl
      _ = ruleL m ε ε₀ (n + 1) := (ruleL_succ m ε ε₀ n).symm

/-- The least power bound exceeds every real number at some rank when its rank
increment is positive. -/
theorem exists_rank_ruleP_gt (m : MetricPar) {ε ε₀ : ℝ}
    (hβ : 0 ≤ m.β) (hη : 0 < m.η) (hε : 0 ≤ ε) (h0 : 0 ≤ ε₀)
    (hc : 0 < ruleStepFloor m ε ε₀) (B : ℝ) : ∃ n : ℕ, B < ruleP m ε ε₀ n := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((B - ε₀) / ruleStepFloor m ε ε₀)
  refine ⟨n, ?_⟩
  have hn' : B - ε₀ < (n : ℝ) * ruleStepFloor m ε ε₀ := (div_lt_iff₀ hc).1 hn
  exact (by linarith : B < ε₀ + (n : ℝ) * ruleStepFloor m ε ε₀).trans_le
    (ruleP_lower_linear m hβ hη hε h0 n)

/-- The least long-term-level bound exceeds every real number at some rank when
the power-bound rank increment is positive. -/
theorem exists_rank_ruleL_gt (m : MetricPar) {ε ε₀ : ℝ}
    (hβ : 0 ≤ m.β) (hη : 0 < m.η) (hε : 0 ≤ ε) (h0 : 0 ≤ ε₀)
    (hc : 0 < ruleStepFloor m ε ε₀) (B : ℝ) : ∃ n : ℕ, B < ruleL m ε ε₀ n := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((B - ε₀) / (ruleStepFloor m ε ε₀ / m.η))
  refine ⟨n, ?_⟩
  have hn' : B - ε₀ < (n : ℝ) * (ruleStepFloor m ε ε₀ / m.η) :=
    (div_lt_iff₀ (div_pos hc hη)).1 hn
  exact (by linarith : B < ε₀ + (n : ℝ) * (ruleStepFloor m ε ε₀ / m.η)).trans_le
    (ruleL_lower_linear m hβ hη hε h0 n)

/-- The finite-tree hierarchies on which `BothBounds` quantifies. -/
abbrev TreeHier := OpenHier Unit Unit Bool Unit TreeSt

/-- Errors bounded over the finite-tree class selected by a comparison relation. -/
def BoundsOver (R : TreeHier → TreeHier → ℝ → ℝ → Prop)
    (m : MetricPar) (ε ε₀ : ℝ) (E F : ℕ → ℝ) : Prop :=
  ∀ N N' : TreeHier, N.par = m → R N N' ε ε₀ → N.Ok →
    N'.Ok → N.Sound → N'.Sound → (∀ s, Upto (m.η * ε₀) (N.edgeVL s) (N'.edgeVL s)) →
      ∀ p p', N.Consistent p → N'.Consistent p' → ∀ s,
        |N.L p s - N'.L p' s| ≤ E (N.base.rank s) ∧
          |N.P p s - N'.P p' s| ≤ F (N.base.rank s)

/-- Valid bounds restrict when the comparison relation is weakened. -/
theorem BoundsOver.restrict {R S : TreeHier → TreeHier → ℝ → ℝ → Prop}
    {m : MetricPar} {ε ε₀ : ℝ} {E F : ℕ → ℝ}
    (hRS : ∀ N N' ε ε₀, R N N' ε ε₀ → S N N' ε ε₀)
    (h : BoundsOver S m ε ε₀ E F) : BoundsOver R m ε ε₀ E F := by
  intro N N' hpar hR hOk hOk' hSound hSound' hL p p' hc hc' s
  exact h N N' hpar (hRS N N' ε ε₀ hR) hOk hOk' hSound hSound' hL p p' hc hc' s

/-- Bounds over definitionally different but logically equivalent relations agree. -/
theorem BoundsOver.congr {R S : TreeHier → TreeHier → ℝ → ℝ → Prop}
    {m : MetricPar} {ε ε₀ : ℝ} {E F : ℕ → ℝ}
    (hRS : ∀ N N' ε ε₀, R N N' ε ε₀ ↔ S N N' ε ε₀) :
    BoundsOver R m ε ε₀ E F ↔ BoundsOver S m ε ε₀ E F := by
  constructor
  · intro h
    exact BoundsOver.restrict (R := S) (S := R)
      (fun N N' ε ε₀ hS => (hRS N N' ε ε₀).2 hS) h
  · intro h
    exact BoundsOver.restrict (R := R) (S := S)
      (fun N N' ε ε₀ hR => (hRS N N' ε ε₀).1 hR) h

/-- Bounds for all pairs satisfying `NearOtherActions`. -/
def OtherActionsBounds (m : MetricPar) (ε ε₀ : ℝ) (E F : ℕ → ℝ) : Prop :=
  BoundsOver (fun N N' ε ε₀ => NearOtherActions N N' ε ε₀) m ε ε₀ E F

/-- The same bounds class with the exact extra hypothesis of equal menus. -/
def MatchedOtherActionsBounds (m : MetricPar) (ε ε₀ : ℝ) (E F : ℕ → ℝ) : Prop :=
  BoundsOver (fun N N' ε ε₀ => NearOtherActions N N' ε ε₀ ∧
    ∀ i x, (N'.base.model i).robotMenu x = (N.base.model i).robotMenu x) m ε ε₀ E F

/-- Adding menu equality to `NearOtherActions` recovers exactly `BothBounds`. -/
theorem matchedOtherActionsBounds_iff_bothBounds {m : MetricPar} {ε ε₀ : ℝ} {E F : ℕ → ℝ} :
    MatchedOtherActionsBounds m ε ε₀ E F ↔ BothBounds m ε ε₀ E F := by
  symm
  apply BoundsOver.congr
  intro N N' ε ε₀
  exact near_iff_nearOtherActions_and_menu

/-- With equal menus, the complete least-bound characterization is recovered.
This is an exact-menu result, not a approximate-menu error bound. -/
theorem matchedOtherActionsBounds_iff {m : MetricPar} {ε ε₀ : ℝ} {E F : ℕ → ℝ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (hε : 0 ≤ ε) (h0 : 0 ≤ ε₀) :
    MatchedOtherActionsBounds m ε ε₀ E F ↔
      ∀ n, ruleL m ε ε₀ n ≤ E n ∧ ruleP m ε ε₀ n ≤ F n := by
  rw [matchedOtherActionsBounds_iff_bothBounds]
  exact bothBounds_iff hζ hξ hη hβ hp₀ hω hε h0

/-- Dropping menu equality cannot make the existing least bounds smaller:
any bounds for the larger `NearOtherActions` class also work for `Near`. -/
theorem bothBounds_of_otherActionsBounds {m : MetricPar} {ε ε₀ : ℝ} {E F : ℕ → ℝ}
    (h : OtherActionsBounds m ε ε₀ E F) : BothBounds m ε ε₀ E F := by
  apply BoundsOver.restrict (S := fun N N' ε ε₀ => NearOtherActions N N' ε ε₀)
    (fun N N' _ _ hNear => hNear.toNearOtherActions)
  exact h

/-- The lower-bound half of `bothBounds_iff` persists for `NearOtherActions`. -/
theorem otherActionsBounds_lower {m : MetricPar} {ε ε₀ : ℝ} {E F : ℕ → ℝ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (hε : 0 ≤ ε) (h0 : 0 ≤ ε₀)
    (h : OtherActionsBounds m ε ε₀ E F) :
    ∀ n, ruleL m ε ε₀ n ≤ E n ∧ ruleP m ε ε₀ n ≤ F n :=
  (bothBounds_iff hζ hξ hη hβ hp₀ hω hε h0).1
    (bothBounds_of_otherActionsBounds h)

/-- At scaled error parameters, every valid pair of bounds must dominate the
same scaled least bounds, even when menu equality is not assumed. -/
theorem otherActionsBounds_scaled_lower {m : MetricPar} {ε ε₀ t : ℝ} {E F : ℕ → ℝ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (ht : 0 ≤ t) (hε : 0 ≤ ε) (h0 : 0 ≤ ε₀)
    (h : OtherActionsBounds m (t * ε) (t * ε₀) E F) :
    ∀ n, t * ruleL m ε ε₀ n ≤ E n ∧ t * ruleP m ε ε₀ n ≤ F n := by
  have hlower := otherActionsBounds_lower (ε := t * ε) (ε₀ := t * ε₀)
    hζ hξ hη hβ hp₀ hω (mul_nonneg ht hε) (mul_nonneg ht h0) h
  intro n
  have hn := hlower n
  rw [ruleL_scale m ε ε₀ t ht n, ruleP_scale m ε ε₀ t ht n] at hn
  exact hn

end SafeAgents.Rough.MenuLeast

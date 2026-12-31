import Trial.Power.WideMovePicked
import Trial.Power.WideMoveMeasurable

/-!
# Congruence lemmas for the continuum Move criterion

The rank congruence theorems in `WideMoveCongr` are specialized here to `movePower` and to
one-state updates.  The terminal-state versions transport `FollowsMove` and `PickedMove` without
changing any choice at a state where the model continues.
-/

namespace SafeAgents

open MeasureTheory Constrained

namespace WideOpen

variable {H A Ar J S Y : Type} [MeasurableSpace Y] {O : WideOpen H A Ar J S Y}
  [Fintype Ar] [Fintype H] [Fintype A] {m : MetricPar} {Vbar : H → S → ℝ} {VLbar : S → ℝ}
  {φ φ' : S → Ar → ℝ}

/-- Present power has the same lower-rank and present-state congruence as `wideP`. -/
theorem movePower_congr_now_m10 (hO : O.Fits) (hζ : 0 < m.ζ)
    (hφ : IsBehaviour φ) (hφ' : IsBehaviour φ') (x : S)
    (hl : ∀ y, O.rank y < O.rank x → φ y = φ' y) (hnow : φ x = φ' x) :
    O.movePower m Vbar φ x = O.movePower m Vbar φ' x := by
  exact wideP_congr_now hO hζ hφ hφ' x hl hnow

/-- Present power is unchanged by changes at terminal states. -/
theorem movePower_congr_later_m10 (hO : O.Fits) (hζ : 0 < m.ζ)
    (hφ : IsBehaviour φ) (hφ' : IsBehaviour φ') (x : S)
    (hl : ∀ y, y ∉ O.terminal → O.rank y < O.rank x → φ y = φ' y)
    (hnow : x ∉ O.terminal → φ x = φ' x) :
    O.movePower m Vbar φ x = O.movePower m Vbar φ' x := by
  exact wideP_congr_later hO hζ hφ hφ' x hl hnow

/-- A one-state update does not change present power at a lower-rank state. -/
theorem movePower_update_eq_of_rank_lt_m10 [DecidableEq S] (hO : O.Fits) (hζ : 0 < m.ζ)
    {p : S → Ar → ℝ} (hp : IsBehaviour p) {x : S} {q : Ar → ℝ}
    (hq : q ∈ lawsOn (Finset.univ.toList : List Ar)) {y : S}
    (hy : O.rank y < O.rank x) :
    O.movePower m Vbar (Function.update p x q) y = O.movePower m Vbar p y := by
  classical
  have hp' : IsBehaviour (Function.update p x q) := isBehaviour_update_of_lawsOn hp hq
  apply movePower_congr_now_m10 hO hζ hp' hp y
  · intro z hz
    have hzx : z ≠ x := by
      intro h
      subst z
      exact (Nat.lt_irrefl _ (hz.trans hy))
    rw [Function.update_of_ne hzx]
  · have hyx : y ≠ x := by
      intro h
      subst y
      exact (Nat.lt_irrefl _ hy)
    rw [Function.update_of_ne hyx]

/-- Present power is independent of choices at terminal states. -/
theorem movePower_congr_terminal_m10 (hO : O.Fits) (hζ : 0 < m.ζ)
    (hφ : IsBehaviour φ) (hφ' : IsBehaviour φ')
    (h : ∀ y, y ∉ O.terminal → φ y = φ' y) (x : S) :
    O.movePower m Vbar φ x = O.movePower m Vbar φ' x := by
  exact movePower_congr_later_m10 hO hζ hφ hφ' x
    (fun y hy _ => h y hy) (fun hx => h x hx)

/-- The Move action value is independent of choices at terminal states. -/
theorem wideQMove_congr_terminal_m10 (hO : O.Fits) (hζ : 0 < m.ζ)
    (hφ : IsBehaviour φ) (hφ' : IsBehaviour φ')
    (h : ∀ y, y ∉ O.terminal → φ y = φ' y) {x : S} (hx : x ∉ O.terminal) (b : Ar) :
    (O.under φ).wideQMove m Vbar VLbar x b =
      (O.under φ').wideQMove m Vbar VLbar x b := by
  apply wideQMove_congr_later hO hζ hφ hφ' hx
  · intro y hy _
    exact h y hy
  · exact movePower_congr_terminal_m10 hO hζ hφ hφ' h x

/-- The soft Move law is independent of choices at terminal states. -/
theorem widePiMove_congr_terminal_m10 (hO : O.Fits) (hζ : 0 < m.ζ)
    (hφ : IsBehaviour φ) (hφ' : IsBehaviour φ')
    (h : ∀ y, y ∉ O.terminal → φ y = φ' y) {x : S} (hx : x ∉ O.terminal) :
    (O.under φ).widePiMove m Vbar VLbar x =
      (O.under φ').widePiMove m Vbar VLbar x := by
  have hQ : (O.under φ).wideQMove m Vbar VLbar x =
      (O.under φ').wideQMove m Vbar VLbar x := by
    funext b
    exact wideQMove_congr_terminal_m10 hO hζ hφ hφ' h hx b
  unfold WideModel.widePiMove
  rw [hQ]

/-- Following the Move rule is invariant under changes at terminal states. -/
theorem followsMove_congr_terminal_m10 (hO : O.Fits) (hζ : 0 < m.ζ)
    (hφ : IsBehaviour φ) (hφ' : IsBehaviour φ')
    (h : ∀ y, y ∉ O.terminal → φ y = φ' y) :
    O.FollowsMove m Vbar VLbar φ ↔ O.FollowsMove m Vbar VLbar φ' := by
  constructor
  · intro hfollow
    refine ⟨hφ', fun x hx b => ?_⟩
    rw [← h x hx, hfollow.2 x hx b]
    exact congrFun (widePiMove_congr_terminal_m10 hO hζ hφ hφ' h hx) b
  · intro hfollow
    refine ⟨hφ, fun x hx b => ?_⟩
    rw [h x hx, hfollow.2 x hx b]
    exact (congrFun (widePiMove_congr_terminal_m10 hO hζ hφ hφ' h hx) b).symm

end WideOpen

end SafeAgents

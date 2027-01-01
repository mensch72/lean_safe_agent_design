import Trial.Power.WideMoveEmpty

/-!
# Uniqueness of the present-stay Move rule with no human players

With `H = Empty`, present power is zero for every behaviour.  Consequently the
stay-inclusive action value at a state depends only on choices at strictly lower
ranks, not on the present choice.  Strong rank induction therefore proves that
all `FollowsMove` behaviours agree wherever the model continues.  Durations and
the metric parameters are arbitrary; in particular this applies to positive
durations and positive `β`, `η`, and `ωr`.
-/

namespace SafeAgents.WideOpen.EmptyMoveUnique

open MeasureTheory

variable {A Ar J S Y : Type} [MeasurableSpace Y]
variable (O : WideOpen Empty A Ar J S Y) [Fintype Ar] [Fintype A]
variable {φ φ' : S → Ar → ℝ} {m : MetricPar}

/-- **No-human uniqueness away from terminal states.**  The induction uses only
nonterminal lower-rank states; terminal choices are irrelevant by
`wideQMove_congr_later`. -/
theorem followsMove_unique_of_empty
    (hO : O.Fits) (hζ : 0 < m.ζ) (Vbar : Empty → S → ℝ) (VLbar : S → ℝ)
    (hφ : O.FollowsMove m Vbar VLbar φ) (hφ' : O.FollowsMove m Vbar VLbar φ')
    {x : S} (hx : x ∉ O.terminal) : φ x = φ' x := by
  have key : ∀ n : ℕ, ∀ y : S, O.rank y = n → y ∉ O.terminal → φ y = φ' y := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro y hrank hy
      subst hrank
      funext b
      rw [hφ.2 y hy b, hφ'.2 y hy b]
      have hQ : (O.under φ).wideQMove m Vbar VLbar y =
          (O.under φ').wideQMove m Vbar VLbar y := by
        funext c
        apply SafeAgents.WideOpen.wideQMove_congr_later (O := O) (m := m)
          (Vbar := Vbar) (VLbar := VLbar) hO hζ hφ.1 hφ'.1 hy
        · intro z hz hzr
          exact ih (O.rank z) hzr z rfl hz
        · rw [EmptyMove.wideP_eq_zero, EmptyMove.wideP_eq_zero]
      unfold WideModel.widePiMove
      rw [hQ]
  exact key (O.rank x) x rfl hx

/-- If there are no terminal states, the no-human Move behaviour is globally unique. -/
theorem followsMove_eq_of_empty_of_no_terminal
    (hO : O.Fits) (hζ : 0 < m.ζ) (hterm : ∀ x, x ∉ O.terminal)
    (Vbar : Empty → S → ℝ) (VLbar : S → ℝ)
    (hφ : O.FollowsMove m Vbar VLbar φ) (hφ' : O.FollowsMove m Vbar VLbar φ') :
    φ = φ' := by
  funext x
  exact followsMove_unique_of_empty O hO hζ Vbar VLbar hφ hφ' (hterm x)

/-- Every no-human Move behaviour agrees with the explicit rank-recursive behaviour
wherever the model continues. -/
theorem eq_rankBehaviour_of_followsMove_of_empty [Nonempty Ar]
    (hO : O.Fits) (hζ : 0 < m.ζ) (Vbar : Empty → S → ℝ) (VLbar : S → ℝ)
    (hφ : O.FollowsMove m Vbar VLbar φ) {x : S} (hx : x ∉ O.terminal) :
    φ x = EmptyMove.behaviour O m Vbar VLbar x := by
  exact followsMove_unique_of_empty O hO hζ Vbar VLbar hφ
    (EmptyMove.followsMove_behaviour O m Vbar VLbar hO hζ) hx

/-- **Positive-duration existence with a unique nonterminal part.**  This packages
the existing no-human rank construction with the new uniqueness theorem. -/
theorem exists_followsMove_and_unique_of_empty [Nonempty Ar]
    (hO : O.Fits) (hζ : 0 < m.ζ)
    (Vbar : Empty → S → ℝ) (VLbar : S → ℝ) :
    ∃ φ, O.FollowsMove m Vbar VLbar φ ∧
      ∀ φ', O.FollowsMove m Vbar VLbar φ' →
        ∀ x ∉ O.terminal, φ' x = φ x := by
  obtain ⟨φ, hφ⟩ := EmptyMove.exists_followsMove_of_empty O m Vbar VLbar hO hζ
  refine ⟨φ, hφ, fun φ' hφ' x hx => ?_⟩
  exact followsMove_unique_of_empty O hO hζ Vbar VLbar hφ' hφ hx

end SafeAgents.WideOpen.EmptyMoveUnique

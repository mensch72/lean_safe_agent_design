import Trial.Mind.BeliefRecall
import Trial.Mind.Embedded

/-!
# Perfect recall alone does not make the posterior independent of the own policy

`Trial/Mind/BeliefRecall.lean` proves that a sensor showing the AI player its own label and action
(`SeesOwnPlay`) gives the core's `PerfectRecall` on the route I form whose memory is the view
(`perfectRecall_of_recordsView`), and `SafeAgents.Mind.posterior_update` proves that the
normalised filter then does not depend on the AI player's own policy.  The converse fails.

The blind one-move game of `SafeAgents.Mind.Forgetful` has only one decision point on any play,
so the core's `PerfectRecall` holds for its only mover: the own record before that decision is
always empty.  In the route I form whose information states carry the view as memory, the guard
`PerfectRecall` holds too.  The sensor is blind, so the view records no own action.  Two legal
policies that differ only at the mover's own moves (`even` and `left`) both make the blind reading
have mass one, but give different normalised filters: under `even` the two landing states have
weights `1/2` and `1/2`, under `left` they have `1` and `0`.  Hence perfect recall alone does not
yield independence; the sensor hypothesis `SeesOwnPlay` (or an equivalent one) is needed.
-/

namespace SafeAgents.Mind.RecallNotEnough

open SafeAgents.Mind
open SafeAgents.Mind.Forgetful

/-- The route I form with the view as memory for the blind one-move game. -/
abbrev blindRecall : EventGameForm
    (Forgetful.sig.withInfo (Option (List Unit))) (Forgetful.St × List Unit) ℚ (WaitLaw ℚ) :=
  recallForm Forgetful.game () Forgetful.blind

/-- The route I form is well formed. -/
theorem blindRecall_wf : blindRecall.WF :=
  augmentInfo_wf Forgetful.game (fun i (μ : List Unit) => if i = () then some μ else none)
    (fun μ _ _ _ => μ) (fun μ e y a x' => μ ++ [Forgetful.blind e y a x']) Forgetful.game_wf

/-- The rank of the start state of the route I form. -/
theorem rank_start : blindRecall.rank (Forgetful.St.s0, ([] : List Unit)) = 1 := rfl

/-- The route I form obeys the rank law. -/
theorem rankLaw : blindRecall.RankLaw :=
  augmentInfo_rankLaw Forgetful.game (fun i (μ : List Unit) => if i = () then some μ else none)
    (fun μ _ _ _ => μ) (fun μ e y a x' => μ ++ [Forgetful.blind e y a x'])
    Forgetful.game_wf.rank_lt

/-- The core predicate `PerfectRecall` holds for the mover on the route I form: every history has
length at most one, so any two own records before a last move of the mover are empty. -/
theorem blindRecall_perfectRecall :
    blindRecall.PerfectRecall (Forgetful.St.s0, ([] : List Unit)) () := by
  intro h h' m m' hh hh' _ _ _
  have hnil : h = [] := by
    have hle := blindRecall.isHistory_length_le rankLaw (h ++ [m])
      (Forgetful.St.s0, ([] : List Unit)) hh
    rw [rank_start] at hle
    simp at hle
    cases h with
    | nil => rfl
    | cons _ _ => simp at hle
  have hnil' : h' = [] := by
    have hle := blindRecall.isHistory_length_le rankLaw (h' ++ [m'])
      (Forgetful.St.s0, ([] : List Unit)) hh'
    rw [rank_start] at hle
    simp at hle
    cases h' with
    | nil => rfl
    | cons _ _ => simp at hle
  rw [hnil, hnil']

/-- Lift a policy of the one-move game to the route I form, ignoring the memory component. -/
def polEven :
    StatePolicy (Forgetful.sig.withInfo (Option (List Unit))) (Forgetful.St × List Unit) ℚ :=
  fun e z => Forgetful.even e z.1

/-- Lift the other policy of the one-move game to the route I form. -/
def polLeft :
    StatePolicy (Forgetful.sig.withInfo (Option (List Unit))) (Forgetful.St × List Unit) ℚ :=
  fun e z => Forgetful.left e z.1

/-- The two lifted policies differ only at the mover's own moves. -/
theorem polLeft_eq_update : polLeft = polEven.update () polLeft := by
  funext e z
  simp [polLeft, StatePolicy.update]

/-- The menus of the route I form are those of the one-move game. -/
theorem menuAt_eq (e : Forgetful.sig.E) (z : Forgetful.St × List Unit) :
    blindRecall.menuAt e z = Forgetful.game.menuAt e z.1 := rfl

/-- The lifted even policy is on the menus. -/
theorem polEven_onMenu : polEven.OnMenu blindRecall := by
  intro e z a ha
  rw [menuAt_eq]
  exact Forgetful.even_isPolicy.onMenu e z.1 a ha

/-- The lifted left policy is on the menus. -/
theorem polLeft_onMenu : polLeft.OnMenu blindRecall := by
  intro e z a ha
  rw [menuAt_eq]
  exact Forgetful.left_isPolicy.onMenu e z.1 a ha

/-- The lifted even policy is a policy at the draws. -/
theorem polEven_isPolicy : polEven.IsPolicyAtDraws blindRecall := by
  constructor
  · exact polEven_onMenu
  · intro z p hp hne
    obtain ⟨q, hq, rfl⟩ := FinDist.charges_map_iff.1 hp
    have hne' : Forgetful.game.menuAt q.1 q.2 ≠ [] := by
      simpa [menuAt_eq] using hne
    simpa [polEven] using Forgetful.even_isPolicy.prob z.1 q hq hne'

/-- The lifted left policy is a policy at the draws. -/
theorem polLeft_isPolicy : polLeft.IsPolicyAtDraws blindRecall := by
  constructor
  · exact polLeft_onMenu
  · intro z p hp hne
    obtain ⟨q, hq, rfl⟩ := FinDist.charges_map_iff.1 hp
    have hne' : Forgetful.game.menuAt q.1 q.2 ≠ [] := by
      simpa [menuAt_eq] using hne
    simpa [polLeft] using Forgetful.left_isPolicy.prob z.1 q hq hne'

/-- The blind reading after the even policy has mass one. -/
theorem mass_even :
    (fwd blindRecall polEven (recallSensor Forgetful.blind)
      (FinDist.pure (Forgetful.St.s0, [])) [()]).mass = 1 := by
  decide +kernel

/-- The blind reading after the left policy has mass one. -/
theorem mass_left :
    (fwd blindRecall polLeft (recallSensor Forgetful.blind)
      (FinDist.pure (Forgetful.St.s0, [])) [()]).mass = 1 := by
  decide +kernel

/-- Under the even policy the right landing state has weight `1/2`. -/
theorem weight_even_right :
    (fwd blindRecall polEven (recallSensor Forgetful.blind)
      (FinDist.pure (Forgetful.St.s0, [])) [()]).weight (Forgetful.St.sR, [()]) = 1 / 2 := by
  decide +kernel

/-- Under the left policy the right landing state has weight `0`. -/
theorem weight_left_right :
    (fwd blindRecall polLeft (recallSensor Forgetful.blind)
      (FinDist.pure (Forgetful.St.s0, [])) [()]).weight (Forgetful.St.sR, [()]) = 0 := by
  decide +kernel

/-- The normalised filters of the two legal policies differ. -/
theorem posterior_depends_routeI :
    (normalise (fwd blindRecall polEven (recallSensor Forgetful.blind)
      (FinDist.pure (Forgetful.St.s0, [])) [()])).toFinsupp
    ≠ (normalise (fwd blindRecall polLeft (recallSensor Forgetful.blind)
      (FinDist.pure (Forgetful.St.s0, [])) [()])).toFinsupp := by
  intro h
  have hw := congrArg (fun f : (Forgetful.St × List Unit) →₀ ℚ => f (Forgetful.St.sR, [()])) h
  simp only [FinDist.toFinsupp_apply] at hw
  rw [normalise_weight, normalise_weight, weight_even_right, weight_left_right,
    mass_even, mass_left] at hw
  norm_num at hw

/-- **Perfect recall alone does not give independence of the posterior from the own policy.**
On the route I form with the view as memory of the blind one-move game, the core predicate
`PerfectRecall` holds, the two lifted policies are legal and differ only at the mover's own moves,
both give the blind reading non-zero mass, and their normalised filters differ. -/
theorem perfectRecall_not_independence :
    blindRecall.PerfectRecall (Forgetful.St.s0, ([] : List Unit)) () ∧
      polLeft = polEven.update () polLeft ∧
      polEven.IsPolicyAtDraws blindRecall ∧ polLeft.IsPolicyAtDraws blindRecall ∧
      (normalise (fwd blindRecall polEven (recallSensor Forgetful.blind)
        (FinDist.pure (Forgetful.St.s0, [])) [()])).toFinsupp
      ≠ (normalise (fwd blindRecall polLeft (recallSensor Forgetful.blind)
        (FinDist.pure (Forgetful.St.s0, [])) [()])).toFinsupp :=
  ⟨blindRecall_perfectRecall, polLeft_eq_update, polEven_isPolicy, polLeft_isPolicy,
    posterior_depends_routeI⟩

end SafeAgents.Mind.RecallNotEnough

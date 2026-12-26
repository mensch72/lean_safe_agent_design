import Trial.Resp.ApplyVoid
import Trial.Resp.ApplyRecall

/-!
# Trial: One choice between a good and a bad end: the degrees of responsibility, computed

`OneChoice`: one player, who sees nothing, chooses between a good and a bad end.  The hypotheses
of the theorems on models without uncertainty hold (`game_wf`, `prof_isPolicy`,
`noAbsentMindedness`, `noUncertainty`, `avoidable`), and so does complete information at the draws
(`completeInformationAtDraws`).  The values of the variants 0 to 4 at the two plays are computed by
the kernel (`values_bad`, `values_good`), independently of the theorems: 1 for the bad play and 0
for the good one.  `allAgents_bad` is the instance of `viewRb_lbods_allAgents`; it agrees with the
computed value.
-/

namespace SafeAgents.Resp.OneChoice

/-- the states: the start and the two ends.  The result is a type with three elements. -/
inductive St
  /-- the start -/
  | s0
  /-- the good end -/
  | good
  /-- the bad end -/
  | bad
  deriving DecidableEq

/-- the list of all states.  The result is the instance `Enum St`. -/
instance : Enum St := ⟨[.s0, .good, .bad], fun x => by cases x <;> decide, by decide⟩

/-- the signature: one player, one event type, one information state, two actions.  It has no
parameters; the result is a game signature. -/
@[reducible] def sig : GameSig where
  M := Unit
  E := Unit
  B := Unit
  A := Bool
  kind := fun _ => .player
  owner := fun _ => ()
  menu := fun _ _ => [true, false]

/-- the model: at the start the player moves; the action `true` leads to the good end and `false`
to the bad one.  It has no parameters; the result is a game form over `ℚ`. -/
def game : EventGameForm sig St ℚ where
  info := fun _ _ => ()
  pre := fun
    | .s0 => ⟨[(((), .s0), 1)]⟩
    | _ => ⟨[]⟩
  land := fun
    | _, _, true => ⟨[(.good, 1)]⟩
    | _, _, false => ⟨[(.bad, 1)]⟩
  hold := fun _ => WaitLaw.fixed 1
  wp := fun _ _ => true
  rank := fun
    | .s0 => 1
    | _ => 0

/-- the model is well formed.  The result is `game.WF`. -/
theorem game_wf : game.WF := game.wfB_iff.1 (by decide +kernel)

/-- the profile that takes the action `true` everywhere (the player is opened, so it is not read).
It has no parameters; the result is a profile over `ℚ`. -/
def prof : Profile sig ℚ := fun _ _ => FinDist.pure true

/-- `prof` is a policy.  The result is `prof.IsPolicy`. -/
theorem prof_isPolicy : prof.IsPolicy where
  onMenu := fun _ _ a _ => by cases a <;> simp
  prob := fun _ _ _ => FinDist.isProb_pure _

/-- the player is opened.  The result is the indicator that is `true` everywhere. -/
def opened : sig.M → Bool := fun _ => true

/-- the move with the action `a`.

* `a`: the action

The result is the move from the start to the good end (`true`) or the bad end (`false`). -/
def mv (a : Bool) : Move sig St := ⟨.s0, (), .s0, a, if a then .good else .bad⟩

/-- a play that ends with a move is this move alone.

* `h`, `m`: the moves before and the move
* `hh`: the hypothesis that `h ++ [m]` is a history from the start

The result is `h = []` and `m = mv m.a`. -/
theorem eq_mv {h : List (Move sig St)} {m : Move sig St} (hh : game.IsHistory .s0 (h ++ [m])) :
    h = [] ∧ m = mv m.a := by
  have hmv : ∀ m : Move sig St, m.src = .s0 → game.IsMove m → m = mv m.a := by
    rintro ⟨src, e, y, a, dst⟩ hs ⟨⟨w, hw, -⟩, -, w', hw', -⟩
    simp only at hs
    subst hs
    have h1 := congrArg Prod.fst (List.mem_singleton.1 hw)
    have hy : y = .s0 := congrArg Prod.snd h1
    subst hy
    cases a
    · have hd : dst = .bad := congrArg Prod.fst (List.mem_singleton.1 hw')
      subst hd
      rfl
    · have hd : dst = .good := congrArg Prod.fst (List.mem_singleton.1 hw')
      subst hd
      rfl
  have hend : ∀ (a : Bool) (h : List (Move sig St)), h ≠ [] → ¬ game.IsHistory (mv a).dst h := by
    rintro a (_ | ⟨m₂, h⟩) hne hh
    · exact hne rfl
    · obtain ⟨hs, ⟨⟨w, hw, -⟩, -⟩, -⟩ := hh
      rw [hs] at hw
      cases a <;> exact absurd hw List.not_mem_nil
  cases h with
  | nil => exact ⟨rfl, hmv m hh.1 hh.2.1⟩
  | cons m₁ h =>
      obtain ⟨hs, hm, hh⟩ := hh
      rw [hmv m₁ hs hm] at hh
      exact absurd hh (hend _ _ (by simp))

/-- no label recurs.  The result is `game.NoAbsentMindedness opened .s0`. -/
theorem noAbsentMindedness : game.NoAbsentMindedness opened .s0 :=
  (game.noAbsentMindednessB_iff game_wf.rank_lt opened .s0).1 (by decide +kernel)

/-- the model has no uncertainty besides the choice of the player.  The result is
`NoUncertainty game opened prof .s0`. -/
theorem noUncertainty : NoUncertainty game opened prof .s0 where
  draw := fun h m m' hh hh' => by
    rw [(eq_mv hh).2, (eq_mv hh').2]
    exact ⟨rfl, rfl⟩
  land := fun h m m' hh hh' _ _ ha => by
    rw [(eq_mv hh).2, (eq_mv hh').2, ha]
  ambiguity := fun _ _ _ hk => nomatch hk
  closed := fun _ _ _ _ ho => nomatch ho

/-- the player has complete information at the draws.

* `who`: any group

The result is `CompleteInformationAtDraws game who .s0`. -/
theorem completeInformationAtDraws (who : sig.M → Bool) :
    CompleteInformationAtDraws game who .s0 := fun h h' m m' hh hh' _ _ _ => by
  refine ⟨(eq_mv hh).1.trans (eq_mv hh').1.symm, ?_⟩
  rw [(eq_mv hh).2, (eq_mv hh').2]
  rfl

/-- the outcome set: the plays with a move into the bad end.

* `H`: a history

The result is a proposition, decided by the list. -/
abbrev Bad (H : List (Move sig St)) : Prop := ∃ m ∈ H, m.dst = .bad

/-- the profile that takes the first action of the menu, the good one.  It has no parameters; the
result is a pure profile of the signature of the view. -/
def goodPlan : Responsibility.Profile (treeSig sig (occLabels game opened .s0)) :=
  fun _ => (0 : Fin 2)

/-- the outcome set can be avoided: under `goodPlan` its complement has a probability that is not
0 in the closed model.  The result is the hypothesis `hav` of `view_NRV`. -/
theorem avoidable : closedLike game opened prof (occLabels game opened .s0) goodPlan
    (fun H => ¬ Bad H) (fun _ _ _ => 0) (game.rank .s0) [] .s0 ≠ 0 := by
  decide +kernel

/-- the label of the player in the view.  It has no parameters; the result is a label of the
signature of the view. -/
def theLabel : (treeSig sig (occLabels game opened .s0)).Y := ⟨((), ()), by decide +kernel⟩

/-- the positions of the view with the label of the player: the root alone.  The result is that
there is one position with the label. -/
theorem countLabel_eq_one : (treeView game opened prof .s0).countLabel theLabel = 1 := by
  decide +kernel

/-- both plays are at leaves of the view.

* `a`: the action

The result is that there is a leaf with the history `[mv a]`. -/
theorem exists_leaf_mv : ∀ a : Bool, ∃ q ∈ allPos (treeView game opened prof .s0),
    q.outcome? = some [mv a] := by
  decide +kernel

/-- **the values of the variants at the bad play, computed**: the player bears backward
responsibility 1 under each of the variants 0 to 4.

* `q`: a leaf of the view, with the history `[mv false]`

The result is that at `q` the backward
responsibility of the group of the player is 1 for the measures `clbodm ℚ`, `lbods ℚ`,
`quwods (ownerInfos ℚ)`, `odquws (ownerInfos ℚ)` and `odquwns (ownerInfos ℚ)`. -/
theorem values_bad : ∀ q ∈ allPos (treeView game opened prof .s0),
    q.outcome? = some [mv false] →
      viewRb (Responsibility.clbodm ℚ) game opened prof .s0 Bad {()} q = 1 ∧
      viewRb (Responsibility.lbods ℚ) game opened prof .s0 Bad {()} q = 1 ∧
      viewRb (Responsibility.quwods (Responsibility.ownerInfos ℚ)) game opened prof .s0 Bad {()} q =
        1 ∧
      viewRb (Responsibility.odquws (Responsibility.ownerInfos ℚ)) game opened prof .s0 Bad {()} q =
        1 ∧
      viewRb (Responsibility.odquwns (Responsibility.ownerInfos ℚ)) game opened prof .s0 Bad {()}
        q = 1 := by
  decide +kernel

/-- **the values of the variants at the good play, computed**: the player bears no backward
responsibility under any of the variants 0 to 4.

* `q`: a leaf of the view, with the history `[mv true]`

The result is that at `q` the backward
responsibility of the group of the player is 0 for the measures of `values_bad`. -/
theorem values_good : ∀ q ∈ allPos (treeView game opened prof .s0),
    q.outcome? = some [mv true] →
      viewRb (Responsibility.clbodm ℚ) game opened prof .s0 Bad {()} q = 0 ∧
      viewRb (Responsibility.lbods ℚ) game opened prof .s0 Bad {()} q = 0 ∧
      viewRb (Responsibility.quwods (Responsibility.ownerInfos ℚ)) game opened prof .s0 Bad {()} q =
        0 ∧
      viewRb (Responsibility.odquws (Responsibility.ownerInfos ℚ)) game opened prof .s0 Bad {()} q =
        0 ∧
      viewRb (Responsibility.odquwns (Responsibility.ownerInfos ℚ)) game opened prof .s0 Bad {()}
        q = 0 := by
  decide +kernel

/-- the theorem `viewRb_lbods_allAgents` at the bad play: its hypotheses hold in this model, and
its value is the computed one (`values_bad`, variant 1).

* `q`: a position of the view
* `hq`: the hypothesis that it is the leaf of the bad play

The result is that all deciding movers together bear 1 for the measure `lbods ℚ` (variant 1). -/
theorem allAgents_bad (q : Responsibility.Path (treeView game opened prof .s0))
    (hq : q.outcome? = some [mv false]) :
    viewRb (Responsibility.lbods ℚ) game opened prof .s0 Bad
      (Responsibility.allAgents (treeOwner sig (occLabels game opened .s0))
        (treeSig sig (occLabels game opened .s0))) q = 1 :=
  viewRb_lbods_allAgents game opened prof .s0 Bad game_wf prof_isPolicy noAbsentMindedness
    noUncertainty goodPlan (fun _ _ _ => 0) avoidable q hq ⟨mv false, by simp, rfl⟩

end SafeAgents.Resp.OneChoice

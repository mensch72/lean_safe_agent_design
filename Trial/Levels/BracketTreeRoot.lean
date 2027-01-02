import Trial.Levels.BracketPath
import Trial.Resp.ApplyReading
import Trial.Resp.UnfoldProfile

/-!
# Root tree-view identities and a guaranteed-likelihood bound

For every pure profile of the opened movers and every label-based resolution of ambiguity, the
terminal-outcome core linear value of `closeProfile` is the likelihood in the responsibility tree.
The state-wise guaranteed likelihood lower-bounds each such likelihood and, on a tree-shaped model
whose ambiguity agent observes the state, lower-bounds root `gamma`.  On those models every tree
resolution has a `closeProfile` representative.

These are fixed-policy root identities and a one-sided optimum bound.  They do not prove the reverse
optimum inequality, condition at an internal node, or represent a history-dependent ambiguity
resolution by one state policy without the stated tree-shapedness and observation hypotheses.
-/

namespace SafeAgents.Resp

variable {S : GameSig} {X K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [DecidableEq K] [DecidableEq X]

/-- The movers whose policies `closeProfile` replaces: opened players, chance and ambiguity.
Players outside `opened` keep the closed profile `π`. -/
def closeProfileOpen (S : GameSig) (opened : S.M → Bool) : S.M → Bool :=
  fun i => opened i || decide (S.kind i ≠ Kind.player)

omit [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq X] in
/-- Updating exactly the movers replaced by `closeProfile` leaves its lifted state policy unchanged. -/
private theorem updateGroup_closeProfileOpen
    (G : EventGameForm S X K) (opened : S.M → Bool) (π : Profile S K) (x₀ : X)
    (κ : Responsibility.Profile (treeSig S (occLabels G opened x₀))) (kA : S.Label → ℕ) :
    (G.lift π).updateGroup (closeProfileOpen S opened)
      (G.lift (closeProfile opened π (occLabels G opened x₀) κ kA)) =
        G.lift (closeProfile opened π (occLabels G opened x₀) κ kA) := by
  funext e y
  cases hk : S.kind (S.owner e) with
  | player =>
      by_cases ho : opened (S.owner e) = true <;>
        simp [StatePolicy.updateGroup, EventGameForm.lift, closeProfileOpen,
          closeProfile, hk, ho]
  | chance =>
      simp [StatePolicy.updateGroup, EventGameForm.lift, closeProfileOpen, hk]
  | ambiguity =>
      simp [StatePolicy.updateGroup, EventGameForm.lift, closeProfileOpen, hk]

omit [DecidableEq X] in
/-- The lift of `closeProfile` is a policy at the draws whenever the closed profile `π` is one. -/
private theorem closeProfile_lift_isPolicyAtDraws
    (G : EventGameForm S X K) (opened : S.M → Bool) (π : Profile S K) (x₀ : X)
    (κ : Responsibility.Profile (treeSig S (occLabels G opened x₀))) (kA : S.Label → ℕ)
    (hπ : π.IsPolicy) :
    (G.lift (closeProfile opened π (occLabels G opened x₀) κ kA)).IsPolicyAtDraws G := by
  have hprof : (closeProfile opened π (occLabels G opened x₀) κ kA).IsPolicy :=
    closeProfile_isPolicy opened (occLabels G opened x₀) κ kA hπ
  constructor
  · intro e y a ha
    exact hprof.onMenu e (G.infoAt e y) a ha
  · intro x p _hp hne
    exact hprof.prob p.1 (G.infoAt p.1 p.2) hne

/-- **The core terminal value at the root is the fixed-profile tree likelihood.**  The opened
movers play the pure tree profile `κ`, the ambiguity agent uses the label resolution `kA`, and the
closed movers keep `π`.  The outcome is the terminal-state predicate `bad`. -/
theorem linValue_terminal_eq_like_treeView_closeProfile
    (G : EventGameForm S X K) (opened : S.M → Bool) (π : Profile S K) (x₀ : X)
    (bad : X → Bool) (hG : G.WF) (hπ : π.IsPolicy) (Gr : Responsibility.Group S.M)
    (κ : Responsibility.Profile (treeSig S (occLabels G opened x₀))) (kA : S.Label → ℕ) :
    G.linValue (fun _ => (1 : K)) (G.lift (closeProfile opened π (occLabels G opened x₀) κ kA))
        (fun _ => (0 : K)) (fun _ => (1 : K)) (fun y => if bad y then (1 : K) else 0) x₀ =
      Responsibility.like (treeOwner S (occLabels G opened x₀)) Gr
        (fun H => bad (SafeAgents.EventGameForm.endState x₀ H) = true) κ κ (treeView G opened π x₀)
        (treeRes G opened π (occLabels G opened x₀) (G.rank x₀)
          (fun _ e y => kA (G.label e y)) [] x₀) := by
  classical
  rw [G.linValue_terminal_eq_pathLaw hG
    (closeProfile_lift_isPolicyAtDraws G opened π x₀ κ kA hπ) bad x₀]
  exact (like_treeView_closeProfile G opened π
    (fun H => bad (SafeAgents.EventGameForm.endState x₀ H) = true)
    hG hπ x₀ Gr κ kA).symm

/-- **The state-wise guaranteed likelihood lower-bounds every closed-profile tree likelihood.**
The minimisers are exactly the movers whose policies `closeProfile` replaces.  No `OneSource`,
tree-shapedness or recall hypothesis is needed for this one-sided comparison. -/
theorem coarseGamma_le_like_treeView_closeProfile
    (G : EventGameForm S X K) (opened : S.M → Bool) (π : Profile S K) (x₀ : X)
    (bad : X → Bool) (hG : G.WF) (hπ : π.IsPolicy) (Gr : Responsibility.Group S.M)
    (κ : Responsibility.Profile (treeSig S (occLabels G opened x₀))) (kA : S.Label → ℕ) :
    G.coarseGamma (G.lift π) bad (closeProfileOpen S opened)
        (G.ownRead (fun _ => (1 : K)) (fun _ => (0 : K)) (fun _ => (1 : K))) x₀ ≤
      Responsibility.like (treeOwner S (occLabels G opened x₀)) Gr
        (fun H => bad (SafeAgents.EventGameForm.endState x₀ H) = true) κ κ (treeView G opened π x₀)
        (treeRes G opened π (occLabels G opened x₀) (G.rank x₀)
          (fun _ e y => kA (G.label e y)) [] x₀) := by
  classical
  have hbase : (G.lift π).OnMenu G := by
    intro e y a ha
    exact hπ.onMenu e (G.infoAt e y) a ha
  have hupdate := updateGroup_closeProfileOpen G opened π x₀ κ kA
  have hle := optValue_le_policy
    (bd := fun y => if bad y then (1 : K) else 0)
    (lows := closeProfileOpen S opened)
    (R := G.ownRead (fun _ => (1 : K)) (fun _ => (0 : K)) (fun _ => (1 : K)))
    hG hbase
    (G.readsLE_own hG (fun _ => zero_le_one) _ (fun _ => zero_le_one))
    (G.stepsReadBelow_own hG.rank_lt _ _ _)
    (G.lift (closeProfile opened π (occLabels G opened x₀) κ kA))
    (by
      rw [hupdate]
      exact closeProfile_lift_isPolicyAtDraws G opened π x₀ κ kA hπ)
    x₀
  rw [hupdate, G.optValue_fixed_eq_linValue] at hle
  exact hle.trans_eq (linValue_terminal_eq_like_treeView_closeProfile
    G opened π x₀ bad hG hπ Gr κ kA)

/-- **Every tree resolution has a core-value representative on a tree-shaped model.**  If the
ambiguity agent observes the state, then for every resolution `r` there is a label resolution `kA`
for which the fixed-profile core terminal value equals the tree likelihood under `r`. -/
theorem exists_linValue_closeProfile_eq_like_treeView_of_treeShaped
    (G : EventGameForm S X K) (opened : S.M → Bool) (π : Profile S K) (x₀ : X)
    (bad : X → Bool) (hG : G.WF) (hπ : π.IsPolicy) (hT : G.TreeShaped x₀)
    (hA : G.AmbiguityObservesState) (Gr : Responsibility.Group S.M)
    (κ : Responsibility.Profile (treeSig S (occLabels G opened x₀)))
    (r : Responsibility.Res (treeView G opened π x₀)) :
    ∃ kA : S.Label → ℕ,
      G.linValue (fun _ => (1 : K))
          (G.lift (closeProfile opened π (occLabels G opened x₀) κ kA))
          (fun _ => (0 : K)) (fun _ => (1 : K))
          (fun y => if bad y then (1 : K) else 0) x₀ =
        Responsibility.like (treeOwner S (occLabels G opened x₀)) Gr
          (fun H => bad (SafeAgents.EventGameForm.endState x₀ H) = true) κ κ
          (treeView G opened π x₀) r := by
  classical
  have hrange := range_like_treeView_closeProfile G opened π
    (fun H => bad (SafeAgents.EventGameForm.endState x₀ H) = true) hG hπ hT hA Gr κ
  obtain ⟨kA, hkA⟩ := (Set.ext_iff.mp hrange
    (Responsibility.like (treeOwner S (occLabels G opened x₀)) Gr
      (fun H => bad (SafeAgents.EventGameForm.endState x₀ H) = true) κ κ
      (treeView G opened π x₀) r)).1 ⟨r, rfl⟩
  refine ⟨kA, ?_⟩
  rw [G.linValue_terminal_eq_pathLaw hG
    (closeProfile_lift_isPolicyAtDraws G opened π x₀ κ kA hπ) bad x₀]
  exact hkA

/-- **At the root, the state-wise guaranteed likelihood lower-bounds tree `gamma`.**  On a
tree-shaped model whose ambiguity agent observes the state, every resolution has a `closeProfile`
representative, so the fixed-profile bound applies to a profile and resolution attaining `gamma`.
The reverse inequality is not asserted. -/
theorem coarseGamma_le_gamma_treeView_root
    (G : EventGameForm S X K) (opened : S.M → Bool) (π : Profile S K) (x₀ : X)
    (bad : X → Bool) (hG : G.WF) (hπ : π.IsPolicy) (hT : G.TreeShaped x₀)
    (hA : G.AmbiguityObservesState) (Gr : Responsibility.Group S.M) :
    G.coarseGamma (G.lift π) bad (closeProfileOpen S opened)
        (G.ownRead (fun _ => (1 : K)) (fun _ => (0 : K)) (fun _ => (1 : K))) x₀ ≤
      Responsibility.gamma (treeOwner S (occLabels G opened x₀)) Gr
        (fun H => bad (SafeAgents.EventGameForm.endState x₀ H) = true)
        (treeView G opened π x₀) (.here : Responsibility.Path (treeView G opened π x₀)) := by
  classical
  unfold Responsibility.gamma
  rw [Responsibility.gammaT_eq_full]
  simp only [Responsibility.Path.subtree_here]
  obtain ⟨κ, hκ⟩ := Responsibility.exists_pmin_eq
    (fun c : Responsibility.Profile (treeSig S (occLabels G opened x₀)) =>
      Responsibility.rmin (treeView G opened π x₀) fun r =>
        Responsibility.like (treeOwner S (occLabels G opened x₀)) ∅
          (fun H => bad (SafeAgents.EventGameForm.endState x₀ H) = true) c c
          (treeView G opened π x₀) r)
  obtain ⟨r, hr⟩ := Responsibility.exists_rmin_eq
    (fun r => Responsibility.like (treeOwner S (occLabels G opened x₀)) ∅
      (fun H => bad (SafeAgents.EventGameForm.endState x₀ H) = true) κ κ
      (treeView G opened π x₀) r)
  rw [hκ, hr]
  obtain ⟨kA, hkA⟩ := exists_linValue_closeProfile_eq_like_treeView_of_treeShaped
    G opened π x₀ bad hG hπ hT hA ∅ κ r
  have hb := coarseGamma_le_like_treeView_closeProfile
    G opened π x₀ bad hG hπ ∅ κ kA
  exact hb.trans_eq ((linValue_terminal_eq_like_treeView_closeProfile
    G opened π x₀ bad hG hπ ∅ κ kA).symm.trans hkA)

end SafeAgents.Resp

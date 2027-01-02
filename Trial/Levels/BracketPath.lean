import Trial.Levels.BracketInfo
import Trial.Analyst.VersionsError

/-!
# Fixed-policy bracket values are core linear values

With no state-wise minimiser or maximiser, the bracket recursion under the model's own reading
is definitionally the same rank recursion as the core linear metric.  The path-law corollaries
below are for a fixed policy only; they do not identify state-wise or information-policy optima
with responsibility-tree optima.
-/

namespace SafeAgents

variable {S : GameSig} {X K D : Type}

/-- **No optimiser and the model's own reading give exactly the core linear metric**.  No
well-formedness or rank hypothesis is needed: the two sides unfold to the same rank recursion. -/
theorem EventGameForm.optValue_fixed_eq_linValue [Semiring K] [LinearOrder K]
    (G : EventGameForm S X K D) (w : Move S X → K) (σ : StatePolicy S X K)
    (cm κ : Move S X → K) (bd : X → K) :
    G.optValue σ bd (fun _ => false) (fun _ => false) (G.ownRead w cm κ) =
      G.linValue w σ cm κ bd := by
  unfold EventGameForm.optValue Staged.value EventGameForm.linValue linSolve
  congr 1
  funext x v
  simp only [EventGameForm.optStaged, Staged.withChoice, Staged.step, Staged.linear,
    EventGameForm.ownRead, linStep, linConst, linKernel, EventGameForm.moveLaw,
    FinKernel.toKern, FinDist.expect_toFinsupp, FinDist.expect_map, FinDist.expect_reweight,
    FinDist.expect_bind, Bool.false_eq_true, ↓reduceIte, add_assoc, ← FinDist.expect_add_fun]

/-- **A terminal-outcome linear value is its path-law probability**.  The fuel `G.rank x`
suffices by the rank law; the induction is on that fuel, not on a numerical horizon. -/
theorem EventGameForm.linValue_terminal_eq_pathLaw [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [WaitWF D] {G : EventGameForm S X K D} (hG : G.WF)
    {σ : StatePolicy S X K} (hσ : σ.IsPolicyAtDraws G) (bad : X → Bool) (x : X) :
    G.linValue (fun _ => (1 : K)) σ (fun _ => (0 : K)) (fun _ => (1 : K))
        (fun y => if bad y then (1 : K) else 0) x =
      (G.pathLawFrom σ x).expect
        (fun h => if bad (endState x h) then (1 : K) else 0) := by
  have hend : ∀ (n : ℕ) (y : X), G.isTerminal y = true →
      G.linValue (fun _ => (1 : K)) σ (fun _ => (0 : K)) (fun _ => (1 : K))
          (fun z => if bad z then (1 : K) else 0) y =
        (G.pathLaw σ n y).expect (fun h => if bad (endState y h) then (1 : K) else 0) := by
    intro n y ht
    rw [G.linValue_of_terminal hG.rank_lt _ hσ.onMenu _ _ _ ht]
    cases n <;> simp [EventGameForm.pathLaw, ht, endState, FinDist.pure, FinDist.expect] <;> rfl
  have key : ∀ (n : ℕ) (y : X), G.rank y ≤ n →
      G.linValue (fun _ => (1 : K)) σ (fun _ => (0 : K)) (fun _ => (1 : K))
          (fun z => if bad z then (1 : K) else 0) y =
        (G.pathLaw σ n y).expect (fun h => if bad (endState y h) then (1 : K) else 0) := by
    intro n
    induction n with
    | zero =>
        intro y hy
        apply hend
        by_contra hnt
        have hnt' : G.isTerminal y = false := by simpa using hnt
        obtain ⟨m, hm, hmy⟩ := G.exists_move hG hσ hnt'
        have hlt := hG.rank_lt m hm
        rw [hmy] at hlt
        omega
    | succ n ih =>
        intro y hy
        by_cases ht : G.isTerminal y = true
        · exact hend _ y ht
        · have ht0 : G.isTerminal y = false := by simpa using ht
          rw [G.linValue_of_not_terminal hG.rank_lt _ hσ.onMenu _ _ _ ht0,
            EventGameForm.pathLaw, ht0]
          simp only [Bool.false_eq_true, ↓reduceIte, one_mul, zero_add, FinDist.expect_bind,
            FinDist.expect_map]
          refine FinDist.expect_congr _ _ _ fun m hm hm0 => ?_
          obtain ⟨hs, hmv, -⟩ := G.moveLaw_charges hσ.onMenu ⟨m.2, hm, hm0⟩
          have hlt := hG.rank_lt m.1 hmv
          rw [hs] at hlt
          have hr : G.rank m.1.dst ≤ n := by omega
          rw [ih m.1.dst hr]
          refine FinDist.expect_congr _ _ _ fun h hh hh0 => ?_
          rw [EventGameForm.endState_cons]
  exact key (G.rank x) x le_rfl

/-- **A fixed information policy has the core linear value of its lifted state policy**. -/
theorem EventGameForm.infoValue_eq_linValue [Semiring K] [LinearOrder K]
    (G : EventGameForm S X K D) (w : Move S X → K) (σ : StatePolicy S X K)
    (cm κ : Move S X → K) (bd : X → K) (grp : S.M → Bool) (τ : InfoPolicy S K) :
    G.infoValue σ bd grp τ (G.ownRead w cm κ) =
      G.linValue w (σ.updateGroup grp (G.liftInfo grp τ)) cm κ bd := by
  unfold EventGameForm.infoValue
  exact G.optValue_fixed_eq_linValue w _ cm κ bd

/-- **A legal information policy's terminal-outcome value is its path-law probability**.  This
is a fixed-policy identity; it does not identify an information-policy optimum with a
responsibility-tree optimum or a conditional value at an internal node. -/
theorem EventGameForm.infoValue_terminal_eq_pathLaw [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [WaitWF D] {G : EventGameForm S X K D} (hG : G.WF)
    {σ : StatePolicy S X K} (bad : X → Bool) (grp : S.M → Bool) (τ : InfoPolicy S K)
    (hτ : (σ.updateGroup grp (G.liftInfo grp τ)).IsPolicyAtDraws G) (x : X) :
    G.infoValue σ (fun y => if bad y then (1 : K) else 0) grp τ
        (G.ownRead (fun _ => (1 : K)) (fun _ => (0 : K)) (fun _ => (1 : K))) x =
      (G.pathLawFrom (σ.updateGroup grp (G.liftInfo grp τ)) x).expect
        (fun h => if bad (endState x h) then (1 : K) else 0) := by
  rw [G.infoValue_eq_linValue]
  exact G.linValue_terminal_eq_pathLaw hG hτ bad x

end SafeAgents

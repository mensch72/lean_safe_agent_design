import SafeAgents.Mind.BeliefOcc

/-!
# The occupation measure and the filter in the law of the paths (plan task 5.2)

The statements of task 5.2 that compare the recursive quantities of `SafeAgents/Mind/Belief.lean`
with the law `pathLawFrom` of the complete histories, proved:

* `occ_eq_pathLaw`: the occupation measure at `x` is the mass of the complete histories through
  `x`.
* `fwd_eq_viewMass`: **the filter theorem, forward form**: the filter from the point mass at the
  start state gives `x` the mass of the complete histories whose first moves show the readings and
  end at `x`.
* `bayes_pathConsistent`, `resetAt_pathConsistent`: the rules `bayes` and `resetAt b₀` are
  consistent with the path law (they rest on the filter theorem).

The proofs.  Both comparisons hold for the law `pathLaw σ n` of the paths of at most `n` moves, for
every `n` of at least the rank of the start state (`pathLaw_visits_mass`, `pathLaw_view_mass`): by
induction on `n` and on the readings, along the first move (`pathLaw_filter_mass_succ`).  A path
law is a probability, which gives the mass 1 where every path counts.
-/

namespace SafeAgents
namespace Mind

open EventGameForm

variable {S : GameSig} {X K D Ω : Type}

/-! ## The law of the paths, by the first move -/

/-- the mass that a test leaves of a point mass.

* `K`: the scalars, the weights
* `α`: the points
* `[Semiring K]`: weights are added and multiplied
* `p`: the test
* `a`: the point

The result is 1 if `p a` holds and 0 otherwise. -/
theorem FD.mass_filter_pure [Semiring K] {α : Type} (p : α → Bool) (a : α) :
    ((FinDist.pure a : FinDist K α).filter p).mass = if p a = true then 1 else 0 := by
  rw [FinDist.mass_eq_expect, FD.expect_filter, FinDist.expect_pure]

/-- no move starts at a terminal state.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `[Zero K]`: the weight 0
* `G`: the form
* `x`: the state
* `ht`: `x` is terminal
* `m`: the move
* `hm`: `m` is a move of `G`

The result is `m.src ≠ x`. -/
theorem src_ne_of_isTerminal [Zero K] (G : EventGameForm S X K D) {x : X}
    (ht : G.isTerminal x = true) (m : Move S X) (hm : G.IsMove m) : m.src ≠ x := by
  rintro rfl
  obtain ⟨w, hw, -⟩ := hm.1
  rw [List.isEmpty_iff.1 ht] at hw
  cases hw

/-- the two cases of the law of the paths of at most `n` moves, for `n` at least the rank of the
start state.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `[Semiring K]`: weights are added and multiplied
* `G`: the form
* `σ`: the state policy
* `hG`: `G` satisfies the rank law
* `n`: the bound on the number of moves
* `x`: the start state
* `hn`: the rank of `x` is at most `n`

The result is: either the law is the point mass at the empty path and no move starts at `x`, or
`n` is a successor and `x` is not terminal. -/
theorem pathLaw_cases [Semiring K] (G : EventGameForm S X K D) (σ : StatePolicy S X K)
    (hG : G.RankLaw) (n : ℕ) (x : X) (hn : G.rank x ≤ n) :
    (G.pathLaw σ n x = FinDist.pure [] ∧ ∀ m, G.IsMove m → m.src ≠ x)
      ∨ ∃ k, n = k + 1 ∧ G.isTerminal x = false := by
  cases n with
  | zero =>
    refine Or.inl ⟨rfl, fun m hm hs => ?_⟩
    have := hG m hm
    rw [hs] at this
    omega
  | succ n =>
    cases ht : G.isTerminal x with
    | true => exact Or.inl ⟨by simp [pathLaw, ht], src_ne_of_isTerminal G ht⟩
    | false => exact Or.inr ⟨n, rfl, rfl⟩

/-- the mass that a test leaves of the law of the paths, by the first move.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `[Semiring K]`: weights are added and multiplied
* `G`: the form
* `σ`: the state policy
* `n`: the bound on the number of the later moves
* `x`: the start state
* `ht`: `x` is not terminal
* `p`: the test of the paths

The result is the mean, over the first move `m`, of the mass that the test of the paths `m :: c`
leaves of the law of the paths `c` from the landing state. -/
theorem pathLaw_filter_mass_succ [Semiring K] (G : EventGameForm S X K D) (σ : StatePolicy S X K)
    (n : ℕ) (x : X) (ht : G.isTerminal x = false) (p : List (Move S X) → Bool) :
    ((G.pathLaw σ (n + 1) x).filter p).mass
      = (G.moveLaw σ x).expect fun m =>
          ((G.pathLaw σ n m.dst).filter fun c => p (m :: c)).mass := by
  have h : G.pathLaw σ (n + 1) x
      = (G.moveLaw σ x).bind fun m => (G.pathLaw σ n m.dst).map (m :: ·) := by
    simp [pathLaw, ht]
  rw [h, FD.filter_bind, FinDist.mass_bind]
  refine congrArg _ (funext fun m => ?_)
  rw [FD.filter_map, FD.mass_map]
  rfl

/-! ## The occupation measure -/

/-- the occupation measure gives its start state the mass 1.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `[Semiring K]`: weights are added and multiplied
* `G`: the form
* `σ`: the state policy
* `hG`: `G` satisfies the rank law
* `hσ`: σ plays actions of the menus only
* `x`: the start state

The result is `occ G σ x x = 1`. -/
theorem occ_self [Semiring K] (G : EventGameForm S X K D) (σ : StatePolicy S X K)
    (hG : G.RankLaw) (hσ : σ.OnMenu G) (x : X) : occ G σ x x = 1 := by
  rw [occ_eq G σ hG hσ x, Finsupp.add_apply, FD.expect_apply,
    expect_moveLaw_eq_zero G σ hσ x _ fun m hm hs => ?_, add_zero]
  · exact Finsupp.single_eq_same
  · by_contra h0
    have h1 := occ_rank_le G σ hG hσ m.dst x h0
    have h2 := hG m hm
    rw [hs] at h2
    omega

/-- the occupation measure at another state than its start, by the first move.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `[Semiring K]`: weights are added and multiplied
* `G`: the form
* `σ`: the state policy
* `hG`: `G` satisfies the rank law
* `hσ`: σ plays actions of the menus only
* `x₀`: the start state
* `x`: the state counted
* `hx`: `x` is not the start state

The result is `occ G σ x₀ x = (G.moveLaw σ x₀).expect fun m => occ G σ m.dst x`. -/
theorem occ_apply_of_ne [Semiring K] (G : EventGameForm S X K D) (σ : StatePolicy S X K)
    (hG : G.RankLaw) (hσ : σ.OnMenu G) {x₀ x : X} (hx : x₀ ≠ x) :
    occ G σ x₀ x = (G.moveLaw σ x₀).expect fun m => occ G σ m.dst x := by
  rw [occ_eq G σ hG hσ x₀, Finsupp.add_apply, FD.expect_apply]
  exact (congrArg (· + _) (Finsupp.single_eq_of_ne' hx)).trans (zero_add _)

/-- the mass of the paths of at most `n` moves that pass through `x`, for `n` at least the rank of
the start state, is the occupation measure at `x`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: an ordered semiring of weights
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `[DecidableEq X]`: the test `x ∈ visits x₀ c`
* `G`: the form
* `σ`: the state policy
* `hG`: `G` is well formed
* `hσ`: σ is a policy at the draws
* `x`: the state counted
* `n`: the bound on the number of moves
* `x₀`: the start state

With the unnamed hypothesis that the rank of `x₀` is at most `n`, the result is the equation of
that mass and `occ G σ x₀ x`. -/
theorem pathLaw_visits_mass [Semiring K] [PartialOrder K] [IsOrderedRing K] [WaitWF D]
    [DecidableEq X] (G : EventGameForm S X K D) (σ : StatePolicy S X K) (hG : G.WF)
    (hσ : σ.IsPolicyAtDraws G) (x : X) (n : ℕ) :
    ∀ x₀ : X, G.rank x₀ ≤ n →
      ((G.pathLaw σ n x₀).filter fun c => decide (x ∈ visits x₀ c)).mass = occ G σ x₀ x := by
  have hR := hG.rank_lt
  have hM := hσ.onMenu
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x₀ hn
    by_cases hx : x₀ = x
    · subst hx
      have h1 : ((G.pathLaw σ n x₀).filter fun c => decide (x₀ ∈ visits x₀ c))
          = G.pathLaw σ n x₀ := by
        simp [FinDist.filter, visits]
      rw [h1, (G.pathLaw_isProb hG σ hσ n x₀).2, occ_self G σ hR hM]
    · rw [occ_apply_of_ne G σ hR hM hx]
      rcases pathLaw_cases G σ hR n x₀ hn with ⟨hp, hno⟩ | ⟨k, rfl, ht⟩
      · rw [hp, FD.mass_filter_pure,
          expect_moveLaw_eq_zero G σ hM x₀ _ fun m hm hs => absurd hs (hno m hm)]
        simp [visits, Ne.symm hx]
      · rw [pathLaw_filter_mass_succ G σ k x₀ ht]
        refine expect_moveLaw_congr G σ hM x₀ _ _ fun m hm hs => ?_
        have hr := hR m hm
        rw [← ih k (Nat.lt_succ_self k) m.dst (by rw [hs] at hr; omega)]
        have h2 : (fun c : List (Move S X) => decide (x ∈ visits x₀ (m :: c)))
            = fun c => decide (x ∈ visits m.dst c) := by
          funext c
          simp [visits, Ne.symm hx]
        rw [h2]

/-- the occupation measure at `x` is the mass of the complete histories from `x₀` that pass
through `x` (by the rank law, at most once).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: an ordered semiring of weights
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `[DecidableEq X]`: the test `x ∈ visits x₀ c`
* `G`: the form
* `σ`: the state policy
* `hG`: `G` is well formed
* `hσ`: σ is a policy at the draws
* `x₀`: the start state
* `x`: the state counted

The result is the equation of `occ G σ x₀ x` and the mass of those histories.
-/
theorem occ_eq_pathLaw [Semiring K] [PartialOrder K] [IsOrderedRing K] [WaitWF D] [DecidableEq X]
    (G : EventGameForm S X K D) (σ : StatePolicy S X K) (hG : G.WF) (hσ : σ.IsPolicyAtDraws G)
    (x₀ x : X) :
    occ G σ x₀ x = ((G.pathLawFrom σ x₀).filter fun c => decide (x ∈ visits x₀ c)).mass :=
  (pathLaw_visits_mass G σ hG hσ x _ x₀ le_rfl).symm

/-! ## The filter theorem, forward form -/

section ViewTest

variable [DecidableEq Ω] [DecidableEq X]

/-- the test of `viewMass`: the first moves of a path show the readings and end at `x` (a device
of the proof).

* `S`, `X`: the signature and the states
* `Ω`: the readings
* `[DecidableEq Ω]`, `[DecidableEq X]`: the tests of the readings and of the end state
* `see`: the sensor
* `x`: the end state
* `x₀`: the start state
* `o`: the readings
* `c`: the path

The value is true if `c` has at least as many moves as `o` has readings, its first moves show `o`,
and they end at `x`. -/
def viewTest (see : Sensor S X Ω) (x x₀ : X) (o : List Ω) (c : List (Move S X)) : Bool :=
  decide (o.length ≤ c.length ∧ view see (c.take o.length) = o ∧
    EventGameForm.endState x₀ (c.take o.length) = x)

/-- without readings, the test compares the start state.

* `S`, `X`: the signature and the states
* `Ω`: the readings
* `[DecidableEq Ω]`, `[DecidableEq X]`: the tests of the readings and of the end state
* `see`: the sensor
* `x`: the end state
* `x₀`: the start state
* `c`: the path

The result is `viewTest see x x₀ [] c = decide (x₀ = x)`. -/
theorem viewTest_nil (see : Sensor S X Ω) (x x₀ : X) (c : List (Move S X)) :
    viewTest see x x₀ [] c = decide (x₀ = x) := by
  simp [viewTest, view, EventGameForm.endState]

/-- the empty path shows no reading.

* `S`, `X`: the signature and the states
* `Ω`: the readings
* `[DecidableEq Ω]`, `[DecidableEq X]`: the tests of the readings and of the end state
* `see`: the sensor
* `x`: the end state
* `x₀`: the start state
* `ω`: the first reading
* `o`: the other readings

The result is `viewTest see x x₀ (ω :: o) [] = false`. -/
theorem viewTest_cons_nil (see : Sensor S X Ω) (x x₀ : X) (ω : Ω) (o : List Ω) :
    viewTest see x x₀ (ω :: o) [] = false := by
  simp [viewTest]

/-- the test of a path with a first move: this move shows the first reading, and the rest passes
the test from the landing state.

* `S`, `X`: the signature and the states
* `Ω`: the readings
* `[DecidableEq Ω]`, `[DecidableEq X]`: the tests of the readings and of the end state
* `see`: the sensor
* `x`: the end state
* `x₀`: the start state
* `ω`: the first reading
* `o`: the other readings
* `m`: the first move
* `c`: the other moves

The result is the equation of the test and the conjunction. -/
theorem viewTest_cons_cons (see : Sensor S X Ω) (x x₀ : X) (ω : Ω) (o : List Ω) (m : Move S X)
    (c : List (Move S X)) :
    viewTest see x x₀ (ω :: o) (m :: c)
      = (decide (see.ofMove m = ω) && viewTest see x m.dst o c) := by
  by_cases h : see.ofMove m = ω <;>
    simp [viewTest, view, h, endState_cons]

/-- the filter from the point mass at `x₀` gives `x` the mass that the test of the readings leaves
of the law of the paths of at most `n` moves, for `n` at least the rank of `x₀`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[DecidableEq Ω]`, `[DecidableEq X]`: the tests of the readings and of the end state
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: an ordered semiring of weights
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `G`: the form
* `σ`: the state policy
* `see`: the sensor
* `hG`: `G` is well formed
* `hσ`: σ is a policy at the draws
* `x`: the state
* `o`: the readings
* `n`: the bound on the number of moves
* `x₀`: the start state

With the unnamed hypothesis that the rank of `x₀` is at most `n`, the result is the equation of
the two masses. -/
theorem pathLaw_view_mass [Semiring K] [PartialOrder K] [IsOrderedRing K] [WaitWF D]
    (G : EventGameForm S X K D) (σ : StatePolicy S X K) (see : Sensor S X Ω) (hG : G.WF)
    (hσ : σ.IsPolicyAtDraws G) (x : X) (o : List Ω) :
    ∀ (n : ℕ) (x₀ : X), G.rank x₀ ≤ n →
      (fwd G σ see (FinDist.pure x₀) o).toFinsupp x
        = ((G.pathLaw σ n x₀).filter (viewTest see x x₀ o)).mass := by
  have hR := hG.rank_lt
  have hM := hσ.onMenu
  induction o with
  | nil =>
    intro n x₀ _
    rw [FinDist.mass_eq_expect, FD.expect_filter]
    simp only [viewTest_nil, decide_eq_true_eq]
    show (FinDist.pure x₀ : FinDist K X).toFinsupp x = _
    rw [FinDist.toFinsupp_pure, Meas.pure, Finsupp.single_apply]
    split_ifs with hx
    · rw [← FinDist.mass_eq_expect, (G.pathLaw_isProb hG σ hσ n x₀).2]
    · exact (FD.expect_eq_zero _ _ fun _ _ => rfl).symm
  | cons ω o ih =>
    intro n x₀ hn
    rw [fwd_pure_cons, FD.expect_apply]
    rcases pathLaw_cases G σ hR n x₀ hn with ⟨hp, hno⟩ | ⟨k, rfl, ht⟩
    · rw [hp, FD.mass_filter_pure, viewTest_cons_nil,
        expect_moveLaw_eq_zero G σ hM x₀ _ fun m hm hs => absurd hs (hno m hm)]
      simp
    · rw [pathLaw_filter_mass_succ G σ k x₀ ht]
      refine expect_moveLaw_congr G σ hM x₀ _ _ fun m hm hs => ?_
      have hr := hR m hm
      simp only [viewTest_cons_cons]
      by_cases h : see.ofMove m = ω
      · rw [ite_eq_left h, ih k m.dst (by rw [hs] at hr; omega)]
        simp only [h, decide_true, Bool.true_and]
      · rw [ite_eq_right h, FinDist.mass_eq_expect, FD.expect_filter]
        simp only [h, decide_false, Bool.false_and]
        exact (FD.expect_eq_zero _ _ fun _ _ => rfl).symm

end ViewTest

/-- **the filter theorem, forward form** (task 5.2).

The filter from the point mass at `x₀` gives `x` the mass `viewMass`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: an ordered semiring of weights
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `[DecidableEq Ω]`, `[DecidableEq X]`: the tests of the readings and of the end state
* `G`: the form
* `σ`: the state policy
* `see`: the sensor
* `hG`: `G` is well formed
* `hσ`: σ is a policy at the draws
* `x₀`: the start state
* `o`: the readings
* `x`: the state

The result is `(fwd G σ see (FinDist.pure x₀) o) x = viewMass G σ see x₀ o x`. -/
theorem fwd_eq_viewMass [Semiring K] [PartialOrder K] [IsOrderedRing K] [WaitWF D]
    [DecidableEq Ω] [DecidableEq X] (G : EventGameForm S X K D) (σ : StatePolicy S X K)
    (see : Sensor S X Ω) (hG : G.WF) (hσ : σ.IsPolicyAtDraws G) (x₀ : X) (o : List Ω) (x : X) :
    (fwd G σ see (FinDist.pure x₀) o).toFinsupp x = viewMass G σ see x₀ o x :=
  pathLaw_view_mass G σ see hG hσ x o _ x₀ le_rfl

/-! ## Two update rules are consistent with the path law -/

section Candidates

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D] [DecidableEq Ω]

/-- **`bayes` is consistent with the path law** (from the filter theorem `fwd_eq_viewMass`).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field of weights
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `[DecidableEq Ω]`: the test of the reading

The result is `PathConsistent bayes`. -/
theorem bayes_pathConsistent : PathConsistent (bayes : UpdateRule S X K D Ω) := by
  classical
  intro G σ see x₀ o hG hσ
  have hm := moveLaw_nonNeg G σ hG hσ
  have hp : (FinDist.pure x₀ : FinDist K X).NonNeg := (FinDist.isProb_pure _).1
  have hv : (fwd G σ see (FinDist.pure x₀) o).toFinsupp = (viewLaw G σ see x₀ o).toFinsupp := by
    ext x
    rw [fwd_eq_viewMass G σ see hG hσ, viewLaw_apply]
  rw [← normalise_pure x₀, bayes_run, fwdPost_eq G σ see hm hp, ← hv]
  exact normalise_isPosteriorOf (fwd_nonNeg G σ see hm hp o)

/-- **`resetAt` is consistent with the path law**.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field of weights
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `[DecidableEq Ω]`: the test of the reading
* `[DecidableEq K]`: the test of mass zero
* `b₀`: the belief after a reading of probability zero

The result is `PathConsistent (resetAt b₀)`. -/
theorem resetAt_pathConsistent [DecidableEq K] (b₀ : FinDist K X) :
    PathConsistent (resetAt b₀ : UpdateRule S X K D Ω) := by
  classical
  intro G σ see x₀ o hG hσ
  have hm := moveLaw_nonNeg G σ hG hσ
  have hp : (FinDist.pure x₀ : FinDist K X).NonNeg := (FinDist.isProb_pure _).1
  have hv : (fwd G σ see (FinDist.pure x₀) o).toFinsupp = (viewLaw G σ see x₀ o).toFinsupp := by
    ext x
    rw [fwd_eq_viewMass G σ see hG hσ, viewLaw_apply]
  rw [← hv]
  rcases resetAt_run b₀ G σ see hG hσ x₀ o with h0 | h1
  · rw [toFinsupp_eq_zero_of_mass_zero (fwd_nonNeg G σ see hm hp o) h0]
    intro x
    simp [Meas.mass]
  · intro x
    rw [h1]
    exact normalise_isPosteriorOf (fwd_nonNeg G σ see hm hp o) x

end Candidates

end Mind
end SafeAgents

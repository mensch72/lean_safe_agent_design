import SafeAgents.Power.Axioms.CountWeightedAx
import Trial.Power.CountInfoFork

/-!
# Trial: step G4: REC and (C1) with observed states as waypoints force `ζ = 1` (wave 12)

What the axioms force when the waypoints of a trajectory goal are the observed states
(`Trial/Power/CountInfoObs.lean`; `notes/phase-a-g-semimarkov.md`, Section 5.4), at unit waits.

`obsReading_exponent_one`: a count that is N2 with full information (`AxiomG4Unit V a ζ`), depends
only on the length and probability of the observed sequences (`AxiomC1Obs`) and meets REC on the
world successors, even grouped by what the human observes (`AxiomRecObs`), has `ζ = 1`.

The two situations of the proof share one world: from 0 the round leads to 1 or 2 with probability
½ each, from 1 to 3 and from 2 to 4. The human does not tell 1 from 2. In the first situation
(`fineObs`) it tells 3 from 4, in the second (`coarseObs`) it does not.

* The world successors of 0 look the same in both: one observation, two states of probability ½
  with the count `1 + a^ζ`. REC therefore gives 0 the same count.
* The observed sequences differ: after the common first observation the first situation has two
  sequences of probability ½, the second has one of probability 1. By (C1) the counts are those of
  the chains with full information `stemChain` and `lineChain`, `1 + a^ζ (1 + 2 (a/2)^ζ)` and
  `1 + a^ζ (1 + a^ζ)`.

They agree only for `2 (½)^ζ = 1`.

**Status**: proved in Lean, with the standard axioms only; the axioms are definitions for review.
-/

namespace SafeAgents

/-! ### The theorem -/

/-- **With observed states as waypoints, REC and (C1) force `ζ = 1`** (step G4, the note's Section
5.4): a count that is N2 with `a` and `ζ` with full information at unit waits, depends only on
the (length, probability) of the observed sequences, and meets REC on the pairs of the world
successors, grouped by what the human observes, exists only for `ζ = 1`.

**Status**: proved in Lean (`obsReadingExponentOne`).

The result is the proposition. -/
def ObsReadingExponentOne : Prop :=
  ∀ (V : InfoCountObject ℝ) (a ζ : ℝ), 0 < a → AxiomG4Unit V a ζ → AxiomC1Obs V → AxiomRecObs V →
    ζ = 1

/-- `ObsReadingExponentOne` holds: the fork under `fineObs` and under `coarseObs` has the same
grouped pairs at the root (`fork_cellPairs`), and the observed sequences of `stemChain` and of
`lineChain`; so `2 (a/2)^ζ = a^ζ`.

The result is `ObsReadingExponentOne`. -/
theorem obsReadingExponentOne : ObsReadingExponentOne := by
  intro V a ζ ha hF hC hR
  have nd4 : ([0, 1, 2, 3] : List (Fin 4)).Nodup := by decide
  have nd3 : ([0, 1, 2] : List (Fin 3)).Nodup := by decide
  have hA := forkChain.obsModel_obsAdm (b := fineObs) (L := [0, 1, 2, 3]) nd4 (by decide)
  have hB := forkChain.obsModel_obsAdm (b := coarseObs) (L := [0, 1, 2]) nd3 (by decide)
  -- the counts at 1 and 2 agree in the two situations
  have e1 := obsC1_eq hC hA hB (h := 0) (h' := 0) (s := 1) (s' := 1)
    ((seqGoals_of_sure forkChain fineObs nd4 (o := 2) rfl (fun f => (fork_expect f).2.1) rfl
      (by decide)).trans (seqGoals_of_sure forkChain coarseObs nd3 (o := 2) rfl
        (fun f => (fork_expect f).2.1) rfl (by decide)).symm)
  have e2 := obsC1_eq hC hA hB (h := 0) (h' := 0) (s := 2) (s' := 2)
    ((seqGoals_of_sure forkChain fineObs nd4 (o := 3) rfl (fun f => (fork_expect f).2.2.1) rfl
      (by decide)).trans (seqGoals_of_sure forkChain coarseObs nd3 (o := 2) rfl
        (fun f => (fork_expect f).2.2.1) rfl (by decide)).symm)
  -- REC at the root
  have e0 := obsRec_eq hR hA hB (h := 0) (h' := 0) (s := 0) (s' := 0)
    ((fork_cellPairs V nd4 rfl (by decide)).trans
      ((congrArg₂ (fun x y : ℝ => ({{(1 / 2, x), (1 / 2, y)}} : Multiset (Multiset (ℝ × ℝ))))
        e1 e2).trans (fork_cellPairs V nd3 rfl (by decide)).symm))
  -- (C1) at the root: the counts of the chains with full information
  have fA := obsC1_eq hC hA stemChain.chainModel_obsAdm fork_seqGoals_fine
  have fB := obsC1_eq hC hB lineChain.chainModel_obsAdm fork_seqGoals_coarse
  have gA := hF stemChain.chainModel unitPolicy 0 0
    ⟨FinChain.chainModel_singletonDag, unitPolicy_isPolicy _ fun _ => rfl⟩
  have gB := hF lineChain.chainModel unitPolicy 0 0
    ⟨FinChain.chainModel_singletonDag, unitPolicy_isPolicy _ fun _ => rfl⟩
  have e := (gA.symm.trans (fA.symm.trans (e0.trans fB))).trans gB
  rw [stem_n2Count, line_n2Count] at e
  have hp : 0 < a ^ ζ := Real.rpow_pos_of_pos ha ζ
  rw [Real.mul_rpow ha.le (by norm_num)] at e
  have h2 : 2 * ((1 : ℝ) / 2) ^ ζ = 1 := by
    have := mul_left_cancel₀ hp.ne' (add_left_cancel e)
    have h3 : a ^ ζ * (2 * ((1 : ℝ) / 2) ^ ζ) = a ^ ζ * 1 := by linarith
    exact mul_left_cancel₀ hp.ne' h3
  refine half_rpow_injective (y := 1) ?_
  rw [Real.rpow_one]
  linarith

end SafeAgents

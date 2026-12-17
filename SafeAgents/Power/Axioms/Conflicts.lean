import SafeAgents.Power.Axioms.TwoState
import SafeAgents.Power.Axioms.Findings

/-!
# The conflicts of (I7) under coverage

Step U8 of `notes/phase-a-ip-findings.md`, Section 7: the core lemma of Section 2.2 of that note
and the three conflicts of its Sections 2.3 to 2.5, on the Round domain, with the two-state
models `A`, `B`, `X` of `SafeAgents/Power/Axioms/TwoState.lean` (step U2) and their products
under `RoundModel.prodPolicy unitPolicy unitPolicy`.

* **The core lemma** `conflictI7Core`: over any linearly ordered field, (C2a), (C3w), (I1a),
  the monotone part of (I2a) (`IPIncreasing`) and (I7o) contradict each other once the goal
  `{t}` has the same capability at `s` in `B` and in `X`, and the pair goal `({t}, {t})` the
  same capability at `(s, s)` in `B × B` and in `B × X`.
* **The conflicts**: `ConflictI7Coverage`, where (C4a) gives the two equalities (the four
  capabilities are taken at a state outside the goal and not terminal, which moves surely to a
  state of the goal: one recursion step from the point mass at 1); `ConflictI7CoverageArch`,
  where (C1a) gives them (the same states, the same target, the same law of the trajectories);
  `ConflictC3I7`, from `ConflictI7Coverage` over ℝ with (C3) ⇒ (C3w) (`ReadingRelationsC`).

**Status**: proved in Lean, with the standard axioms only (`propext`, `Classical.choice`,
`Quot.sound`). Not used: the model `A`, (I4a), the continuity part of (I2a), and in
`ConflictI7CoverageArch` the instance `[Archimedean K]`; in `ConflictC3I7` (C1a), (C5a), (C6a),
(CM), (I3a), (I5a), (I6a) and the strict part of (C3). The three statements and their
docstrings were moved from `Trial/Power/Axioms/Findings.lean`; only their statuses changed, and
the docstring of `ConflictI7Coverage` gained one sentence on its proof.
-/

namespace SafeAgents

/-! ### The core lemma -/

/-- **The core of the conflicts of (I7) under coverage** (`notes/phase-a-ip-findings.md`,
Section 2.2): on the Round domain over a linearly ordered field, no capability and individual
power satisfy (C2a), (C3w), (I1a), the monotone part of (I2a) and (I7o) if the goal `{t}` has
the same capability `c` at `s` in `B` and in `X`, and the pair goal `({t}, {t})` the same
capability `d` at `(s, s)` in `B × B` and in `B × X`. (C4a) and (C1a) each give both equalities
in this form (`ConflictI7Coverage`, `ConflictI7CoverageArch`). The proof: by (C3w) and (C2a)
both `B` and `X` have the profile `{1, c}` at `s`, so the same power by (I1a); (I7o) then gives
`B × B` and `B × X` the same power at `(s, s)`, where their profiles are `0 ::ₘ r` and `e ::ₘ r`
with `r = {1, 0, d}`, and `e ≠ 0` by (C2a) (the pair goal `({t}, {s, t})` is reached at
`(t, t)`); the monotone part of (I2a) makes the two powers differ, whatever the sign of `e`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `C`: the object of the goal-attainment capability on the Round domain
* `I`: the object of individual power on the Round domain
* `hC2`: (C2a) for `C` on the Round domain
* `hC3`: (C3w) for `C` on the Round domain
* `hI1`: (I1a) for `C` and `I` on the Round domain
* `hI2`: the monotone part of (I2a) (`IPIncreasing`) for `C` and `I` on the Round domain
* `hI7`: (I7o) for `I` on the Round domain
* `hc`: the capability of the goal `{t}` (`tOnly`) at `s`, for the human `0` under
  `unitPolicy`, is the same in `B` (`twoStateB K`) and in `X` (`twoStateX K`)
* `hd`: the capability of the pair goal `({t}, {t})` at `(s, s)`, for the human `0` under
  `prodPolicy unitPolicy unitPolicy`, is the same in `B × B` and in `B × X`

The result is `False`: the hypotheses contradict each other. -/
theorem conflictI7Core (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (C : RoundGACObject K) (I : RoundIPObject K)
    (hC2 : AxiomC2a C (roundDomain K)) (hC3 : AxiomC3w C (roundDomain K))
    (hI1 : AxiomI1a C I (roundDomain K)) (hI2 : IPIncreasing C I (roundDomain K))
    (hI7 : AxiomI7o I (roundDomain K))
    (hc : C.val (twoStateB K) unitPolicy 0 .tOnly .s =
      C.val (twoStateX K) unitPolicy 0 .tOnly .s)
    (hd : C.val ((twoStateB K).prod (twoStateB K)) (RoundModel.prodPolicy unitPolicy unitPolicy)
        0 (.tOnly, .tOnly) (.s, .s) =
      C.val ((twoStateB K).prod (twoStateX K)) (RoundModel.prodPolicy unitPolicy unitPolicy)
        0 (.tOnly, .tOnly) (.s, .s)) :
    False := by
  have hB := twoStateB_adm K
  have hX := twoStateX_adm K
  have hBB := twoStateModel_prod_adm (twoStateB_wf K) (twoStateB_wf K)
  have hBX := twoStateModel_prod_adm (twoStateB_wf K) (twoStateX_wf K)
  -- the goals that contain the present state have capability 1 ((C3w))
  have one_B : C.val (twoStateB K) unitPolicy 0 .sOnly .s = 1 :=
    (hC3 _ _ 0 _ _ hB (twoStateModel_mem_goals.2 (by decide))).1 rfl
  have one_X : C.val (twoStateX K) unitPolicy 0 .both .s = 1 :=
    (hC3 _ _ 0 _ _ hX (twoStateModel_mem_goals.2 (by decide))).1 rfl
  have one_BB : C.val ((twoStateB K).prod (twoStateB K))
      (RoundModel.prodPolicy unitPolicy unitPolicy) 0 (.sOnly, .sOnly) (.s, .s) = 1 :=
    (hC3 _ _ 0 _ _ hBB (twoStateModel_prod_mem_goals.2 (by decide))).1 rfl
  have one_BX : C.val ((twoStateB K).prod (twoStateX K))
      (RoundModel.prodPolicy unitPolicy unitPolicy) 0 (.sOnly, .both) (.s, .s) = 1 :=
    (hC3 _ _ 0 _ _ hBX (twoStateModel_prod_mem_goals.2 (by decide))).1 rfl
  -- the pair goals reached neither at `(s, s)` nor at `(t, t)` have capability 0 ((C2a))
  have zero_BB₁ : C.val ((twoStateB K).prod (twoStateB K))
      (RoundModel.prodPolicy unitPolicy unitPolicy) 0 (.sOnly, .tOnly) (.s, .s) = 0 := by
    rw [hC2 _ _ 0 _ _ hBB (twoStateModel_prod_mem_goals.2 (by decide)),
      twoStateModel_prod_reachProb]
    simp [twoStateModel_prod_target, twoStateTarget]
  have zero_BB₂ : C.val ((twoStateB K).prod (twoStateB K))
      (RoundModel.prodPolicy unitPolicy unitPolicy) 0 (.tOnly, .sOnly) (.s, .s) = 0 := by
    rw [hC2 _ _ 0 _ _ hBB (twoStateModel_prod_mem_goals.2 (by decide)),
      twoStateModel_prod_reachProb]
    simp [twoStateModel_prod_target, twoStateTarget]
  have zero_BX : C.val ((twoStateB K).prod (twoStateX K))
      (RoundModel.prodPolicy unitPolicy unitPolicy) 0 (.sOnly, .tOnly) (.s, .s) = 0 := by
    rw [hC2 _ _ 0 _ _ hBX (twoStateModel_prod_mem_goals.2 (by decide)),
      twoStateModel_prod_reachProb]
    simp [twoStateModel_prod_target, twoStateTarget]
  -- the pair goal `({t}, {s, t})` is reached at `(t, t)`: its capability `e` is not 0 ((C2a))
  have ne_BX : C.val ((twoStateB K).prod (twoStateX K))
      (RoundModel.prodPolicy unitPolicy unitPolicy) 0 (.tOnly, .both) (.s, .s) ≠ 0 := by
    rw [Ne, hC2 _ _ 0 _ _ hBX (twoStateModel_prod_mem_goals.2 (by decide)),
      twoStateModel_prod_reachProb]
    simp [twoStateModel_prod_target, twoStateTarget]
  -- (I1a): `B` and `X` have the profile `{1, c}` at `s`, so the same power
  have hIBX : I.val (twoStateB K) unitPolicy 0 .s = I.val (twoStateX K) unitPolicy 0 .s := by
    refine hI1 (capProfile C (twoStateB K) unitPolicy 0 .s) _ _
      ⟨1, _, _, _, _, _, _, 0, .s, hB, rfl, rfl⟩ ⟨1, _, _, _, _, _, _, 0, .s, hX, ?_, rfl⟩
    show ((([C.val (twoStateX K) unitPolicy 0 .both .s,
      C.val (twoStateX K) unitPolicy 0 .tOnly .s] : List K)) : Multiset K) =
      (([C.val (twoStateB K) unitPolicy 0 .sOnly .s,
      C.val (twoStateB K) unitPolicy 0 .tOnly .s] : List K) : Multiset K)
    rw [one_B, one_X, hc]
  -- (I7o) at `B × B` and at `B × X`: the two powers at `(s, s)` are equal
  have heq : I.val ((twoStateB K).prod (twoStateB K))
      (RoundModel.prodPolicy unitPolicy unitPolicy) 0 (.s, .s) =
      I.val ((twoStateB K).prod (twoStateX K))
      (RoundModel.prodPolicy unitPolicy unitPolicy) 0 (.s, .s) := by
    rw [hI7 _ _ _ _ 0 _ _ hB hB hBB.1 (twoStateModel_oneShotAt _) (twoStateModel_oneShotAt _),
      hI7 _ _ _ _ 0 _ _ hB hX hBX.1 (twoStateModel_oneShotAt _) (twoStateModel_oneShotAt _),
      hIBX]
  -- the profiles at `(s, s)`: `0 ::ₘ r` in `B × B` and `e ::ₘ r` in `B × X`, `r = {1, 0, d}`
  set d := C.val ((twoStateB K).prod (twoStateB K))
    (RoundModel.prodPolicy unitPolicy unitPolicy) 0 (.tOnly, .tOnly) (.s, .s)
  set e := C.val ((twoStateB K).prod (twoStateX K))
    (RoundModel.prodPolicy unitPolicy unitPolicy) 0 (.tOnly, .both) (.s, .s)
  have aBB : IPAt C I (roundDomain K) (0 ::ₘ (([1, 0, d] : List K) : Multiset K))
      (I.val ((twoStateB K).prod (twoStateB K))
        (RoundModel.prodPolicy unitPolicy unitPolicy) 0 (.s, .s)) := by
    refine ⟨1, _, _, _, _, _, _, 0, (.s, .s), hBB, ?_, rfl⟩
    show (([_, _, _, d] : List K) : Multiset K) = _
    beta_reduce
    rw [one_BB, zero_BB₁, zero_BB₂]
    exact Multiset.coe_eq_coe.2 (List.Perm.swap _ _ _)
  have aBX : IPAt C I (roundDomain K) (e ::ₘ (([1, 0, d] : List K) : Multiset K))
      (I.val ((twoStateB K).prod (twoStateX K))
        (RoundModel.prodPolicy unitPolicy unitPolicy) 0 (.s, .s)) := by
    refine ⟨1, _, _, _, _, _, _, 0, (.s, .s), hBX, ?_, rfl⟩
    show (([_, _, e, _] : List K) : Multiset K) = _
    beta_reduce
    rw [one_BX, zero_BX, ← hd]
    exact Multiset.coe_eq_coe.2 (List.perm_middle (l₁ := [1, 0]) (l₂ := [d]))
  -- the monotone part of (I2a): `e ≠ 0` makes the two powers differ
  rcases lt_or_gt_of_ne ne_BX with hlt | hgt
  · exact (hI2 _ _ _ _ _ aBX aBB hlt).ne heq.symm
  · exact (hI2 _ _ _ _ _ aBB aBX hgt).ne heq

/-! ### (C4a) gives the two equalities of the core lemma -/

/-- **(C4a) reads the goal `{t}` at `s` of a two-state model as one step from the point mass at
1**: the recursion step `GACStep` holds with the point mass at 1 as the law of the capability at
the next state and the capability of `{t}` at `s` as the capability, since `s` lies outside
`{t}`, is not terminal and moves surely to `t`, where the capability is 1 by (C3w).

* `K`: the scalars (implicit)
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `C`: the object of the goal-attainment capability on the Round domain (implicit)
* `hC3`: (C3w) for `C` on the Round domain
* `goals`: the goal labels of the human of the two-state model (implicit)
* `hwf`: the two-state model with the labels `goals` lies in the Round domain
* `hg`: the label `tOnly` (the goal `{t}`) is listed in `goals`

The result is `GACStep C (roundDomain K) (Meas.pure 1) c`, with `c` the capability of `{t}` at
`s` in `twoStateModel K goals`, for the human `0` under `unitPolicy`. -/
private theorem conflictI7GACStep {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {C : RoundGACObject K} (hC3 : AxiomC3w C (roundDomain K)) {goals : List TwoStateGoal}
    (hwf : (twoStateModel K goals).WF) (hg : TwoStateGoal.tOnly ∈ goals) :
    GACStep C (roundDomain K) (Meas.pure 1)
      (C.val (twoStateModel K goals) unitPolicy 0 .tOnly .s) := by
  have hM : Adm (roundDomain K) (twoStateModel K goals) unitPolicy :=
    ⟨hwf, twoStateModel_isPolicy goals⟩
  refine ⟨1, _, _, _, _, twoStateModel K goals, unitPolicy, 0, .tOnly, .s, hM,
    twoStateModel_mem_goals.2 hg, rfl, rfl, ?_, rfl⟩
  rw [twoStateModel_valueLaw, (hC3 _ _ 0 _ _ hM (twoStateModel_mem_goals.2 hg)).1 rfl]

/-- **(C4a) reads the pair goal `({t}, {t})` at `(s, s)` of a product of two two-state models as
one step from the point mass at 1**: the recursion step `GACStep` holds with the point mass at 1
as the law of the capability at the next state and the capability of `({t}, {t})` at `(s, s)`
as the capability, since `(s, s)` lies outside the pair goal, is not terminal and moves surely
to `(t, t)`, where the capability is 1 by (C3w).

* `K`: the scalars (implicit)
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `C`: the object of the goal-attainment capability on the Round domain (implicit)
* `hC3`: (C3w) for `C` on the Round domain
* `goals₁`, `goals₂`: the goal labels of the human in the two components (implicit)
* `h₁`, `h₂`: the two components lie in the Round domain
* `hg₁`, `hg₂`: the label `tOnly` (the goal `{t}`) is listed in `goals₁` and in `goals₂`

The result is `GACStep C (roundDomain K) (Meas.pure 1) d`, with `d` the capability of
`({t}, {t})` at `(s, s)` in the product of `twoStateModel K goals₁` and
`twoStateModel K goals₂`, for the human `0` under `prodPolicy unitPolicy unitPolicy`. -/
private theorem conflictI7GACStepProd {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {C : RoundGACObject K} (hC3 : AxiomC3w C (roundDomain K))
    {goals₁ goals₂ : List TwoStateGoal} (h₁ : (twoStateModel K goals₁).WF)
    (h₂ : (twoStateModel K goals₂).WF) (hg₁ : TwoStateGoal.tOnly ∈ goals₁)
    (hg₂ : TwoStateGoal.tOnly ∈ goals₂) :
    GACStep C (roundDomain K) (Meas.pure 1)
      (C.val ((twoStateModel K goals₁).prod (twoStateModel K goals₂))
        (RoundModel.prodPolicy unitPolicy unitPolicy) 0 (.tOnly, .tOnly) (.s, .s)) := by
  have hM := twoStateModel_prod_adm h₁ h₂
  have hg : (TwoStateGoal.tOnly, TwoStateGoal.tOnly) ∈
      ((twoStateModel K goals₁).prod (twoStateModel K goals₂)).goals 0 :=
    twoStateModel_prod_mem_goals.2 ⟨hg₁, hg₂⟩
  refine ⟨1, _, _, _, _, (twoStateModel K goals₁).prod (twoStateModel K goals₂), _, 0,
    (.tOnly, .tOnly), (.s, .s), hM, hg, rfl, rfl, ?_, rfl⟩
  rw [twoStateModel_prod_valueLaw, (hC3 _ _ 0 _ _ hM hg).1 rfl]

/-! ### The three conflicts -/

/-- **The conflict of (I7) under coverage, with (C4a)** [proved].  On the Round domain, over
every linearly ordered field, no capability and individual power satisfy (C2a), (C3w), (C4a),
(I1a), (I2a), (I4a) and (I7o).  Two models of two states `s → t` suffice: `A`, with one goal of
both states, and `B`, with the goals `{s}` and `{t}`.  (I7o) on `A × A` gives power 0 to the
profile `(1)`, on `B × B` (with goals of empty sets added by (I4a)) power 0 to the profile
`(1, γ)` with `γ ≠ 0`; with (I4a) the profile `(1, 0)` has power 0 too, against the strict part
of (I2a).  Neither discounting nor multiplicativity is used: a goal that contains the present
state and not the next one cannot be attained at the same time as a goal of the other component
that lies one step ahead.  Since (I7) implies (I7o) (`ReadingRelationsI`), (I7) conflicts with
the same readings.  The products lie in the Round domain by `prod_wf` (proved in the library,
step U1).  The proof goes through `conflictI7Core`, with `B` and `X` in place of `A` and
without (I4a): (C4a) gives its two equalities, as each of the four capabilities is one recursion
step from the point mass at 1.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field

The result: no capability `C` and individual power `I` on the Round domain over `K` satisfy
(C2a), (C3w), (C4a), (I1a), (I2a), (I4a) and (I7o) together. -/
theorem ConflictI7Coverage (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    ¬ ∃ (C : RoundGACObject K) (I : RoundIPObject K),
      AxiomC2a C (roundDomain K) ∧ AxiomC3w C (roundDomain K) ∧ AxiomC4a C (roundDomain K) ∧
      AxiomI1a C I (roundDomain K) ∧ AxiomI2a C I (roundDomain K) ∧
      AxiomI4a C I (roundDomain K) ∧ AxiomI7o I (roundDomain K) := by
  rintro ⟨C, I, hC2, hC3, hC4, hI1, hI2, -, hI7⟩
  exact conflictI7Core K C I hC2 hC3 hI1 hI2.1 hI7
    (hC4 _ _ _ (conflictI7GACStep hC3 (twoStateB_wf K) (by decide))
      (conflictI7GACStep hC3 (twoStateX_wf K) (by decide)))
    (hC4 _ _ _ (conflictI7GACStepProd hC3 (twoStateB_wf K) (twoStateB_wf K) (by decide)
        (by decide))
      (conflictI7GACStepProd hC3 (twoStateB_wf K) (twoStateX_wf K) (by decide) (by decide)))

/-- **The conflict of (I7) under coverage, with (C1a) in place of (C4a)** [proved;
`notes/phase-a-ip-findings.md`, Sections 2.1, 2.2 and 2.4].  Take the models `B` (goals `{s}`,
`{t}`) and `X` (goals `{s, t}`, `{t}`) of two states `s → t`.  (C1a) gives `B` and `X` the same
capability `c` of the goal `{t}` at `s`, and `B × B`, `B × X` the same capability `d` of the goal
`({t}, {t})` at `(s, s)`; so `Φ(B) = Φ(X)` by (I1a), and (I7o) gives
`Φ{1, 0, 0, d} = Φ{1, 0, e, d}` with `e ≠ 0` by (C2a), against the monotone part of (I2a).
`[Archimedean K]` and (I4a) are not used.  (The earlier argument, through the products `Bⁿ` and
`n Φ(1, c) ≤ Φ(1, 1)`, needed `c > 0`, which (C1a), (C2a) and (C3w) do not give.).

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `[Archimedean K]`: the field is Archimedean

The result: no capability `C` and individual power `I` on the Round domain over `K` satisfy
(C1a), (C2a), (C3w), (I1a), (I2a), (I4a) and (I7o) together. -/
theorem ConflictI7CoverageArch (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Archimedean K] :
    ¬ ∃ (C : RoundGACObject K) (I : RoundIPObject K),
      AxiomC1a C (roundDomain K) ∧ AxiomC2a C (roundDomain K) ∧ AxiomC3w C (roundDomain K) ∧
      AxiomI1a C I (roundDomain K) ∧ AxiomI2a C I (roundDomain K) ∧
      AxiomI4a C I (roundDomain K) ∧ AxiomI7o I (roundDomain K) := by
  rintro ⟨C, I, hC1, hC2, hC3, hI1, hI2, -, hI7⟩
  exact conflictI7Core K C I hC2 hC3 hI1 hI2.1 hI7
    (hC1 _ _ 0 _ _ _ 0 _ _ (twoStateB_adm K) (twoStateX_adm K)
      (twoStateModel_mem_goals.2 (by decide)) (twoStateModel_mem_goals.2 (by decide)) rfl
      (by rw [twoStateModel_restLaw, twoStateModel_restLaw]))
    (hC1 _ _ 0 _ _ _ 0 _ _ (twoStateModel_prod_adm (twoStateB_wf K) (twoStateB_wf K))
      (twoStateModel_prod_adm (twoStateB_wf K) (twoStateX_wf K))
      (twoStateModel_prod_mem_goals.2 (by decide)) (twoStateModel_prod_mem_goals.2 (by decide))
      rfl (by rw [twoStateModel_prod_restLaw, twoStateModel_prod_restLaw]))

/-- **The conflict between (C3) and (I7), as the plan words it**: no capability and individual
power satisfy (C1a) to (C6a) with (C3), (CM), (I1a) to (I6a) and (I7o).  On the Round domain it
follows from `ConflictI7Coverage`, which has fewer hypotheses [proved].

It has no parameters; the result: no capability `C` and individual power `I` on the Round domain
over ℝ satisfy (C1a) to (C6a), (CM), (I1a) to (I6a) and (I7o) together. -/
theorem ConflictC3I7 :
    ¬ ∃ (C : RoundGACObject ℝ) (I : RoundIPObject ℝ),
      AxiomC1a C (roundDomain ℝ) ∧ AxiomC2a C (roundDomain ℝ) ∧ AxiomC3 C (roundDomain ℝ) ∧
      AxiomC4a C (roundDomain ℝ) ∧ AxiomC5a C (roundDomain ℝ) ∧ AxiomC6a C (roundDomain ℝ) ∧
      AxiomCM C (roundDomain ℝ) ∧
      AxiomI1a C I (roundDomain ℝ) ∧ AxiomI2a C I (roundDomain ℝ) ∧
      AxiomI3a C I (roundDomain ℝ) ∧ AxiomI4a C I (roundDomain ℝ) ∧
      AxiomI5a C I (roundDomain ℝ) ∧ AxiomI6a C I (roundDomain ℝ) ∧
      AxiomI7o I (roundDomain ℝ) := by
  rintro ⟨C, I, -, hC2, hC3, hC4, -, -, -, hI1, hI2, -, hI4, -, -, hI7⟩
  exact ConflictI7Coverage ℝ ⟨C, I, hC2, (ReadingRelationsC ℝ (roundDomain ℝ) C).2.2.2.1 hC3,
    hC4, hI1, hI2, hI4, hI7⟩

end SafeAgents

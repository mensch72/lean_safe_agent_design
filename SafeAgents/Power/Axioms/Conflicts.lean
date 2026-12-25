import SafeAgents.Power.Axioms.TwoState
import SafeAgents.Power.Axioms.Findings
import SafeAgents.Power.Axioms.AbsorbIP

/-!
# The conflicts of (I7) and (P8) under coverage, and of (L3b)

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
* **The conflict where goals are absorbing** (step U17, Section 2.6 of the note):
  `ConflictC3I7Absorbing`, with the named hypothesis Q1, proved as `conflictC3I7Absorbing`. On
  the part of the Round domain with absorbing goals the conflict of `ConflictI7Coverage` does not
  arise; the proof goes through U16 (`SafeAgents/Power/Axioms/AbsorbIP.lean`: the extensions of
  `C` and `I` have the separable form on the Round domain and agree with `C` and `I` on the
  absorbing part) and the models `X` and `X × X`, whose goals are absorbing
  (`absorb_twoStateX_goalsAbsorbing`, `absorb_prod_goalsAbsorbing`).
* **The conflicts of (P8)** (step W6 of `notes/phase-a-ptl-findings.md`, Section 3.1):
  `ConflictP8Coverage` (with (C4a)) and `ConflictP8CoverageArch` (with (C1a)), through
  `conflictP8Core`, the core lemma with `P` in place of `I`: (P1a) gives `B` and `X` the same
  aggregate, (P8o) then `B × B` and `B × X`, and the strict part of (P2a) for one counted human
  forbids the different powers at `(s, s)`. The model facts that both core lemmas use (the
  profiles of `B`, `X`, `B × B`, `B × X`) are `conflictP8CoreFacts`; the two equalities from
  (C4a) and from (C1a) are shared by the four conflicts.
* **(L3b) against the monotonicity part of (L2)** (step W16 of `notes/phase-a-ptl-findings.md`,
  Sections 5.5 and 6.5): the models `M(q)` (`l3bModel`; one human, `r` moves to `c` with
  probability `q` and to `d` with `1 − q`, the goals `{r, c, d}` and `{r, c}`), which lie in the
  Round domain, with their profiles, plays and laws of the rest of the trajectory; the core
  `l3bCore`; and the new statement `ConflictL3bRaises`: (C2a), (C3w), (I1a), (I2a), (P1a), (P2a),
  (T1a), (T2a), `LPRaises` and (L3b) contradict each other on the Round domain.

**Status**: proved in Lean, with the standard axioms only (`propext`, `Classical.choice`,
`Quot.sound`). Not used: the model `A`, (I4a), the continuity part of (I2a), and in
`ConflictI7CoverageArch` the instance `[Archimedean K]`; in `ConflictC3I7` (C1a), (C5a), (C6a),
(CM), (I3a), (I5a), (I6a) and the strict part of (C3); in `ConflictC3I7Absorbing` (C1a), (C6a),
(CM), (I5a) and (I6a); in the two conflicts of (P8) (I4a), (P0a), the continuity parts of (I2a)
and (P2a), and `[Archimedean K]`; in `ConflictL3bRaises` the continuity parts of (I2a), (P2a)
and (T2a). The six statements and their docstrings were moved from
`Trial/Power/Axioms/Findings.lean` (`ConflictC3I7Absorbing` in step U17, the two conflicts of
(P8) in step W6); only their statuses changed, and the docstring of `ConflictI7Coverage` gained
one sentence on its proof. `ConflictL3bRaises` is new (step W16).
-/

namespace SafeAgents

/-! ### The core lemmas -/

/-- **The model facts of the core lemmas** (`notes/phase-a-ip-findings.md`, Section 2.2, and
`notes/phase-a-ptl-findings.md`, Section 3.1): on the Round domain over a linearly ordered field,
if a capability and an individual power satisfy (C2a), (C3w), (I1a) and the monotone part of
(I2a), and the goal `{t}` has the same capability `c` at `s` in `B` and in `X`, and the pair goal
`({t}, {t})` the same capability `d` at `(s, s)` in `B × B` and in `B × X`, then `B` and `X` have
the same power at `s` and `B × B`, `B × X` different powers at `(s, s)`. The proof: by (C3w) and
(C2a) both `B` and `X` have the profile `{1, c}` at `s`, so the same power by (I1a); at `(s, s)`
the profiles are `0 ::ₘ r` and `e ::ₘ r` with `r = {1, 0, d}`, and `e ≠ 0` by (C2a) (the pair
goal `({t}, {s, t})` is reached at `(t, t)`); the monotone part of (I2a) makes the two powers
differ, whatever the sign of `e`. Used by `conflictI7Core` and `conflictP8Core`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `C`: the object of the goal-attainment capability on the Round domain
* `I`: the object of individual power on the Round domain
* `hC2`: (C2a) for `C` on the Round domain
* `hC3`: (C3w) for `C` on the Round domain
* `hI1`: (I1a) for `C` and `I` on the Round domain
* `hI2`: the monotone part of (I2a) (`IPIncreasing`) for `C` and `I` on the Round domain
* `hc`: the capability of the goal `{t}` (`tOnly`) at `s`, for the human `0` under
  `unitPolicy`, is the same in `B` (`twoStateB K`) and in `X` (`twoStateX K`)
* `hd`: the capability of the pair goal `({t}, {t})` at `(s, s)`, for the human `0` under
  `prodPolicy unitPolicy unitPolicy`, is the same in `B × B` and in `B × X`

The result is the conjunction: the power of the human `0` at `s` under `unitPolicy` is the same
in `B` and in `X`, and its power at `(s, s)` under `prodPolicy unitPolicy unitPolicy` differs
between `B × B` and `B × X`. -/
theorem conflictP8CoreFacts (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (C : RoundGACObject K) (I : RoundIPObject K)
    (hC2 : AxiomC2a C (roundDomain K)) (hC3 : AxiomC3w C (roundDomain K))
    (hI1 : AxiomI1a C I (roundDomain K)) (hI2 : IPIncreasing C I (roundDomain K))
    (hc : C.val (twoStateB K) unitPolicy 0 .tOnly .s =
      C.val (twoStateX K) unitPolicy 0 .tOnly .s)
    (hd : C.val ((twoStateB K).prod (twoStateB K)) (RoundModel.prodPolicy unitPolicy unitPolicy)
        0 (.tOnly, .tOnly) (.s, .s) =
      C.val ((twoStateB K).prod (twoStateX K)) (RoundModel.prodPolicy unitPolicy unitPolicy)
        0 (.tOnly, .tOnly) (.s, .s)) :
    I.val (twoStateB K) unitPolicy 0 .s = I.val (twoStateX K) unitPolicy 0 .s ∧
    I.val ((twoStateB K).prod (twoStateB K))
        (RoundModel.prodPolicy unitPolicy unitPolicy) 0 (.s, .s) ≠
      I.val ((twoStateB K).prod (twoStateX K))
        (RoundModel.prodPolicy unitPolicy unitPolicy) 0 (.s, .s) := by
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
  refine ⟨hIBX, ?_⟩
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
  · exact (hI2 _ _ _ _ _ aBX aBB hlt).ne'
  · exact (hI2 _ _ _ _ _ aBB aBX hgt).ne

/-- **The core of the conflicts of (I7) under coverage** (`notes/phase-a-ip-findings.md`,
Section 2.2): on the Round domain over a linearly ordered field, no capability and individual
power satisfy (C2a), (C3w), (I1a), the monotone part of (I2a) and (I7o) if the goal `{t}` has
the same capability `c` at `s` in `B` and in `X`, and the pair goal `({t}, {t})` the same
capability `d` at `(s, s)` in `B × B` and in `B × X`. (C4a) and (C1a) each give both equalities
in this form (`ConflictI7Coverage`, `ConflictI7CoverageArch`). The proof: by (C3w) and (C2a)
both `B` and `X` have the profile `{1, c}` at `s`, so the same power by (I1a); (I7o) then gives
`B × B` and `B × X` the same power at `(s, s)`, where their profiles are `0 ::ₘ r` and `e ::ₘ r`
with `r = {1, 0, d}`, and `e ≠ 0` by (C2a) (the pair goal `({t}, {s, t})` is reached at
`(t, t)`); the monotone part of (I2a) makes the two powers differ, whatever the sign of `e`
(the model facts are `conflictP8CoreFacts`).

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
  obtain ⟨hIBX, hne⟩ := conflictP8CoreFacts K C I hC2 hC3 hI1 hI2 hc hd
  have hB := twoStateB_adm K
  have hX := twoStateX_adm K
  have hBB := twoStateModel_prod_adm (twoStateB_wf K) (twoStateB_wf K)
  have hBX := twoStateModel_prod_adm (twoStateB_wf K) (twoStateX_wf K)
  -- (I7o) at `B × B` and at `B × X`: the two powers at `(s, s)` are equal
  refine hne ?_
  rw [hI7 _ _ _ _ 0 _ _ hB hB hBB.1 (twoStateModel_oneShotAt _) (twoStateModel_oneShotAt _),
    hI7 _ _ _ _ 0 _ _ hB hX hBX.1 (twoStateModel_oneShotAt _) (twoStateModel_oneShotAt _),
    hIBX]

/-- **The core of the conflicts of (P8) under coverage** (`notes/phase-a-ptl-findings.md`,
Section 3.1): on the Round domain over a linearly ordered field, no capability, individual power
and aggregate satisfy (C2a), (C3w), (I1a), the monotone part of (I2a), (P1a), the monotone part
of (P2a) and (P8o) if the goal `{t}` has the same capability at `s` in `B` and in `X`, and the
pair goal `({t}, {t})` the same capability at `(s, s)` in `B × B` and in `B × X`. The proof: by
`conflictP8CoreFacts` `B` and `X` have the same power at `s`, so the same aggregate by (P1a) (the
human `0` counted, the profile the singleton of its power); (P8o) then gives `B × B` and `B × X`
the same aggregate at `(s, s)`, while their powers there differ, and the monotone part of (P2a)
with the rest of the profile empty makes the aggregates differ.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `C`: the object of the goal-attainment capability on the Round domain
* `I`: the object of individual power on the Round domain
* `P`: the object of present aggregate power on the Round domain
* `hC2`: (C2a) for `C` on the Round domain
* `hC3`: (C3w) for `C` on the Round domain
* `hI1`: (I1a) for `C` and `I` on the Round domain
* `hI2`: the monotone part of (I2a) (`IPIncreasing`) for `C` and `I` on the Round domain
* `hP1`: (P1a) for `I` and `P` on the Round domain
* `hP2`: the monotone part of (P2a) (`PPIncreasing`) for `I` and `P` on the Round domain
* `hP8`: (P8o) for `P` on the Round domain
* `hc`: the capability of the goal `{t}` (`tOnly`) at `s`, for the human `0` under
  `unitPolicy`, is the same in `B` (`twoStateB K`) and in `X` (`twoStateX K`)
* `hd`: the capability of the pair goal `({t}, {t})` at `(s, s)`, for the human `0` under
  `prodPolicy unitPolicy unitPolicy`, is the same in `B × B` and in `B × X`

The result is `False`: the hypotheses contradict each other. -/
theorem conflictP8Core (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (C : RoundGACObject K) (I : RoundIPObject K) (P : RoundPPObject K)
    (hC2 : AxiomC2a C (roundDomain K)) (hC3 : AxiomC3w C (roundDomain K))
    (hI1 : AxiomI1a C I (roundDomain K)) (hI2 : IPIncreasing C I (roundDomain K))
    (hP1 : AxiomP1a I P (roundDomain K)) (hP2 : PPIncreasing I P (roundDomain K))
    (hP8 : AxiomP8o P (roundDomain K))
    (hc : C.val (twoStateB K) unitPolicy 0 .tOnly .s =
      C.val (twoStateX K) unitPolicy 0 .tOnly .s)
    (hd : C.val ((twoStateB K).prod (twoStateB K)) (RoundModel.prodPolicy unitPolicy unitPolicy)
        0 (.tOnly, .tOnly) (.s, .s) =
      C.val ((twoStateB K).prod (twoStateX K)) (RoundModel.prodPolicy unitPolicy unitPolicy)
        0 (.tOnly, .tOnly) (.s, .s)) :
    False := by
  obtain ⟨hIBX, hne⟩ := conflictP8CoreFacts K C I hC2 hC3 hI1 hI2 hc hd
  have hB := twoStateB_adm K
  have hX := twoStateX_adm K
  have hBB := twoStateModel_prod_adm (twoStateB_wf K) (twoStateB_wf K)
  have hBX := twoStateModel_prod_adm (twoStateB_wf K) (twoStateX_wf K)
  -- for the one human counted, the profile is the singleton of its power
  have pp : ∀ {St Ar Ah Γ : Type} (M : RoundModel 1 St Ar Ah Γ K) (πr : St → FinDist K Ar)
      (s : St), Adm (roundDomain K) M πr →
      PPAt I P (roundDomain K) (I.val M πr 0 s ::ₘ 0) (P.val M πr [0] s) :=
    fun M πr s h => ⟨1, _, _, _, _, M, πr, [0], s, h, List.nodup_singleton 0,
      List.cons_ne_nil _ _, rfl, rfl⟩
  -- (P1a): `B` and `X` have the same power at `s`, so the same aggregate
  have hPBX : P.val (twoStateB K) unitPolicy [0] .s = P.val (twoStateX K) unitPolicy [0] .s :=
    hP1 _ _ _ (pp _ _ _ hB) (by rw [hIBX]; exact pp _ _ _ hX)
  -- (P8o) at `B × B` and at `B × X`: the two aggregates at `(s, s)` are equal
  have heq : P.val ((twoStateB K).prod (twoStateB K))
      (RoundModel.prodPolicy unitPolicy unitPolicy) [0] (.s, .s) =
      P.val ((twoStateB K).prod (twoStateX K))
      (RoundModel.prodPolicy unitPolicy unitPolicy) [0] (.s, .s) := by
    rw [hP8 _ _ _ _ _ _ hB hB hBB.1 (twoStateModel_oneShotAt _) (twoStateModel_oneShotAt _),
      hP8 _ _ _ _ _ _ hB hX hBX.1 (twoStateModel_oneShotAt _) (twoStateModel_oneShotAt _),
      hPBX]
  -- the strict part of (P2a) with `r = 0`: different powers would give different aggregates
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (hP2 _ _ _ _ _ (pp _ _ _ hBB) (pp _ _ _ hBX) hlt).ne heq
  · exact (hP2 _ _ _ _ _ (pp _ _ _ hBX) (pp _ _ _ hBB) hgt).ne heq.symm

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

/-- **(C4a) gives the two equalities of the core lemmas**: each of the four capabilities is one
recursion step from the point mass at 1 (`conflictI7GACStep`, `conflictI7GACStepProd`), so (C4a)
makes the capabilities of `{t}` at `s` in `B` and in `X` equal, and those of `({t}, {t})` at
`(s, s)` in `B × B` and in `B × X`.

* `K`: the scalars (implicit)
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `C`: the object of the goal-attainment capability on the Round domain (implicit)
* `hC3`: (C3w) for `C` on the Round domain
* `hC4`: (C4a) for `C` on the Round domain

The result is the conjunction of the two equalities `hc` and `hd` of `conflictI7Core`. -/
private theorem conflictP8EqOfC4a {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {C : RoundGACObject K} (hC3 : AxiomC3w C (roundDomain K)) (hC4 : AxiomC4a C (roundDomain K)) :
    C.val (twoStateB K) unitPolicy 0 .tOnly .s = C.val (twoStateX K) unitPolicy 0 .tOnly .s ∧
    C.val ((twoStateB K).prod (twoStateB K)) (RoundModel.prodPolicy unitPolicy unitPolicy)
        0 (.tOnly, .tOnly) (.s, .s) =
      C.val ((twoStateB K).prod (twoStateX K)) (RoundModel.prodPolicy unitPolicy unitPolicy)
        0 (.tOnly, .tOnly) (.s, .s) :=
  ⟨hC4 _ _ _ (conflictI7GACStep hC3 (twoStateB_wf K) (by decide))
      (conflictI7GACStep hC3 (twoStateX_wf K) (by decide)),
    hC4 _ _ _ (conflictI7GACStepProd hC3 (twoStateB_wf K) (twoStateB_wf K) (by decide)
        (by decide))
      (conflictI7GACStepProd hC3 (twoStateB_wf K) (twoStateX_wf K) (by decide) (by decide))⟩

/-- **(C1a) gives the two equalities of the core lemmas**: in `B` and in `X` the goal `{t}` has
the same target and the same law of the trajectories from `s` (`twoStateModel_restLaw`), and in
`B × B` and `B × X` the pair goal `({t}, {t})` likewise from `(s, s)`
(`twoStateModel_prod_restLaw`).

* `K`: the scalars (implicit)
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `C`: the object of the goal-attainment capability on the Round domain (implicit)
* `hC1`: (C1a) for `C` on the Round domain

The result is the conjunction of the two equalities `hc` and `hd` of `conflictI7Core`. -/
private theorem conflictP8EqOfC1a {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {C : RoundGACObject K} (hC1 : AxiomC1a C (roundDomain K)) :
    C.val (twoStateB K) unitPolicy 0 .tOnly .s = C.val (twoStateX K) unitPolicy 0 .tOnly .s ∧
    C.val ((twoStateB K).prod (twoStateB K)) (RoundModel.prodPolicy unitPolicy unitPolicy)
        0 (.tOnly, .tOnly) (.s, .s) =
      C.val ((twoStateB K).prod (twoStateX K)) (RoundModel.prodPolicy unitPolicy unitPolicy)
        0 (.tOnly, .tOnly) (.s, .s) :=
  ⟨hC1 _ _ 0 _ _ _ 0 _ _ (twoStateB_adm K) (twoStateX_adm K)
      (twoStateModel_mem_goals.2 (by decide)) (twoStateModel_mem_goals.2 (by decide)) rfl
      (by rw [twoStateModel_restLaw, twoStateModel_restLaw]),
    hC1 _ _ 0 _ _ _ 0 _ _ (twoStateModel_prod_adm (twoStateB_wf K) (twoStateB_wf K))
      (twoStateModel_prod_adm (twoStateB_wf K) (twoStateX_wf K))
      (twoStateModel_prod_mem_goals.2 (by decide)) (twoStateModel_prod_mem_goals.2 (by decide))
      rfl (by rw [twoStateModel_prod_restLaw, twoStateModel_prod_restLaw])⟩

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
  obtain ⟨hc, hd⟩ := conflictP8EqOfC4a hC3 hC4
  exact conflictI7Core K C I hC2 hC3 hI1 hI2.1 hI7 hc hd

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
  obtain ⟨hc, hd⟩ := conflictP8EqOfC1a hC1
  exact conflictI7Core K C I hC2 hC3 hI1 hI2.1 hI7 hc hd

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

/-! ### The conflicts of (P8) (step W6) -/

/-- **The conflict of (P8) under coverage** [proved, through `conflictP8Core`].  For one human,
(P0a), (P1a) and (P2a) give `P = Ψ(I_h)` with `Ψ` strictly increasing on realised values; with
`Ψ ∘ Φ` in place of `Φ`, the derivation of `ConflictI7Coverage` applies, without (I7).  Since
(P8a) implies (P8o), (P8a) conflicts with the same readings.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field

The result: no capability `C`, individual power `I` and aggregate `P` on the Round domain over
`K` satisfy (C2a), (C3w), (C4a), (I1a), (I2a), (I4a), (P0a), (P1a), (P2a) and (P8o) together. -/
theorem ConflictP8Coverage (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    ¬ ∃ (C : RoundGACObject K) (I : RoundIPObject K) (P : RoundPPObject K),
      AxiomC2a C (roundDomain K) ∧ AxiomC3w C (roundDomain K) ∧ AxiomC4a C (roundDomain K) ∧
      AxiomI1a C I (roundDomain K) ∧ AxiomI2a C I (roundDomain K) ∧
      AxiomI4a C I (roundDomain K) ∧ AxiomP0a I P (roundDomain K) ∧
      AxiomP1a I P (roundDomain K) ∧ AxiomP2a I P (roundDomain K) ∧
      AxiomP8o P (roundDomain K) := by
  rintro ⟨C, I, P, hC2, hC3, hC4, hI1, hI2, -, -, hP1, hP2, hP8⟩
  obtain ⟨hc, hd⟩ := conflictP8EqOfC4a hC3 hC4
  exact conflictP8Core K C I P hC2 hC3 hI1 hI2.1 hP1 hP2.1 hP8 hc hd

/-- **The conflict of (P8) under coverage, with (C1a) in place of (C4a), over an Archimedean
field** [proved, through `conflictP8Core`; the conditions as in
`ConflictI7CoverageArch`].

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `[Archimedean K]`: the field is Archimedean

The result: no capability `C`, individual power `I` and aggregate `P` on the Round domain over
`K` satisfy (C1a), (C2a), (C3w), (I1a), (I2a), (I4a), (P0a), (P1a), (P2a) and (P8o) together. -/
theorem ConflictP8CoverageArch (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Archimedean K] :
    ¬ ∃ (C : RoundGACObject K) (I : RoundIPObject K) (P : RoundPPObject K),
      AxiomC1a C (roundDomain K) ∧ AxiomC2a C (roundDomain K) ∧ AxiomC3w C (roundDomain K) ∧
      AxiomI1a C I (roundDomain K) ∧ AxiomI2a C I (roundDomain K) ∧
      AxiomI4a C I (roundDomain K) ∧ AxiomP0a I P (roundDomain K) ∧
      AxiomP1a I P (roundDomain K) ∧ AxiomP2a I P (roundDomain K) ∧
      AxiomP8o P (roundDomain K) := by
  rintro ⟨C, I, P, hC1, hC2, hC3, hI1, hI2, -, -, hP1, hP2, hP8⟩
  obtain ⟨hc, hd⟩ := conflictP8EqOfC1a hC1
  exact conflictP8Core K C I P hC2 hC3 hI1 hI2.1 hP1 hP2.1 hP8 hc hd

/-! ### (C3) and (I7) where goals are absorbing (step U17) -/

/-- **The conflict between (C3) and (I7) where goals are absorbing** [proved]: the same statement
on the part of the Round domain with absorbing goals, where the
conflict of `ConflictI7Coverage` does not arise and the strict part of (C3) is what (I7o)
contradicts.  The named hypothesis Q1 (`QuasiArithRepSeq`, rule 8a) was added on 15 December 2026,
since the only argument found uses it (`notes/phase-a-ip-findings.md`, Section 2.6).  Q1 is now a
theorem (`quasiArithRepSeq_holds`), so the conflict holds without a hypothesis.

The claim has no parameters; inside it, the named hypothesis Q1 (`QuasiArithRepSeq`) comes first.
Its conclusion: no capability `C` and individual power `I` on the part of the Round domain over ℝ
with absorbing goals (`absorbingDomain`) satisfy (C1a) to (C6a), (CM), (I1a) to (I6a) and (I7o)
together. -/
def ConflictC3I7Absorbing : Prop :=
  QuasiArithRepSeq → ¬ ∃ (C : RoundGACObject ℝ) (I : RoundIPObject ℝ),
    AxiomC1a C (absorbingDomain ℝ) ∧ AxiomC2a C (absorbingDomain ℝ) ∧
    AxiomC3 C (absorbingDomain ℝ) ∧ AxiomC4a C (absorbingDomain ℝ) ∧
    AxiomC5a C (absorbingDomain ℝ) ∧ AxiomC6a C (absorbingDomain ℝ) ∧
    AxiomCM C (absorbingDomain ℝ) ∧
    AxiomI1a C I (absorbingDomain ℝ) ∧ AxiomI2a C I (absorbingDomain ℝ) ∧
    AxiomI3a C I (absorbingDomain ℝ) ∧ AxiomI4a C I (absorbingDomain ℝ) ∧
    AxiomI5a C I (absorbingDomain ℝ) ∧ AxiomI6a C I (absorbingDomain ℝ) ∧
    AxiomI7o I (absorbingDomain ℝ)

/-- **The goals of `X` are absorbing**: its only state that is not terminal, `s`, lies in the
goal `{s, t}` only, which contains `t`.

It has no parameters; the result is `(twoStateX ℝ).GoalsAbsorbing`. -/
theorem absorb_twoStateX_goalsAbsorbing : (twoStateX ℝ).GoalsAbsorbing := by
  rintro _ g hg x hs hte _ _ _ _ s' _
  have hg' : g ∈ [TwoStateGoal.both, .tOnly] := hg
  cases x
  · rcases List.mem_cons.1 hg' with rfl | hg'
    · rfl
    · rw [List.mem_singleton.1 hg'] at hs
      simp [twoStateModel, twoStateTarget] at hs
  · simp [twoStateModel] at hte

/-- **The law of R1 with `q = 1` is the point mass at 1.**

It has no parameters; the result is `successLaw (1 : ℝ) = Meas.pure 1`. -/
theorem absorb_successLaw_one : successLaw (1 : ℝ) = Meas.pure 1 := by
  simp [successLaw, Meas.pure]

/-- **`γ_C` is the capability one step before the point mass at 1** (`gacCurve_gacStep` at
`q = 1`).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain

The result is `GACStep C (roundDomain ℝ) (Meas.pure 1) (gacGap C)`. -/
theorem absorb_gacGap_gacStep {C : RoundGACObject ℝ} (h2 : AxiomC2a C (roundDomain ℝ))
    (h3 : AxiomC3 C (roundDomain ℝ)) :
    GACStep C (roundDomain ℝ) (Meas.pure 1) (gacGap C) := by
  have := gacCurve_gacStep h2 h3 zero_le_one le_rfl
  rwa [absorb_successLaw_one] at this

/-- **A goal of a two-state model that contains `t` and not `s` has the capability `γ_C` at
`s`**: `s` is outside the goal and not terminal and moves surely to `t`, where the capability is
1 by (C3); so it is one recursion step from the point mass at 1, as `γ_C`
(`absorb_gacGap_gacStep`), and (C4a) makes the two equal.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `goals`: the goal labels of the human of the two-state model (implicit)
* `hwf`: the two-state model with the labels `goals` lies in the Round domain
* `g`: the goal label (implicit)
* `hg`: `g` is listed in `goals`
* `hs`: `s` is not in the goal `g`
* `ht`: `t` is in the goal `g`

The result is `C.val (twoStateModel ℝ goals) unitPolicy 0 g .s = gacGap C`. -/
theorem absorb_twoState_val {C : RoundGACObject ℝ} (h2 : AxiomC2a C (roundDomain ℝ))
    (h3 : AxiomC3 C (roundDomain ℝ)) (h4 : AxiomC4a C (roundDomain ℝ))
    {goals : List TwoStateGoal} (hwf : (twoStateModel ℝ goals).WF) {g : TwoStateGoal}
    (hg : g ∈ goals) (hs : twoStateTarget g .s = false) (ht : twoStateTarget g .t = true) :
    C.val (twoStateModel ℝ goals) unitPolicy 0 g .s = gacGap C := by
  have hM : Adm (roundDomain ℝ) (twoStateModel ℝ goals) unitPolicy :=
    ⟨hwf, twoStateModel_isPolicy goals⟩
  refine h4 _ _ _ ⟨1, _, _, _, _, twoStateModel ℝ goals, unitPolicy, 0, g, .s, hM,
    twoStateModel_mem_goals.2 hg, hs, rfl, ?_, rfl⟩ (absorb_gacGap_gacStep h2 h3)
  rw [twoStateModel_valueLaw, gac_target h3 hM (twoStateModel_mem_goals.2 hg) ht]

/-- **A pair goal of a product of two two-state models that contains `(t, t)` and not `(s, s)`
has the capability `γ_C` at `(s, s)`**: as `absorb_twoState_val`, since `(s, s)` moves surely to
`(t, t)` (`twoStateModel_prod_valueLaw`).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `goals₁`, `goals₂`: the goal labels of the human in the two components (implicit)
* `h₁`, `h₂`: the two components lie in the Round domain
* `g`: the pair goal (implicit)
* `hg`: its components are listed in `goals₁` and in `goals₂`
* `hs`: `(s, s)` is not in the pair goal
* `ht`: `(t, t)` is in the pair goal

The result is that the capability of `g` at `(s, s)` in the product, for the human `0` under
`prodPolicy unitPolicy unitPolicy`, is `gacGap C`. -/
theorem absorb_twoState_prod_val {C : RoundGACObject ℝ} (h2 : AxiomC2a C (roundDomain ℝ))
    (h3 : AxiomC3 C (roundDomain ℝ)) (h4 : AxiomC4a C (roundDomain ℝ))
    {goals₁ goals₂ : List TwoStateGoal} (h₁ : (twoStateModel ℝ goals₁).WF)
    (h₂ : (twoStateModel ℝ goals₂).WF) {g : TwoStateGoal × TwoStateGoal}
    (hg : g.1 ∈ goals₁ ∧ g.2 ∈ goals₂)
    (hs : (twoStateTarget g.1 .s && twoStateTarget g.2 .s) = false)
    (ht : (twoStateTarget g.1 .t && twoStateTarget g.2 .t) = true) :
    C.val ((twoStateModel ℝ goals₁).prod (twoStateModel ℝ goals₂))
      (RoundModel.prodPolicy unitPolicy unitPolicy) 0 g (.s, .s) = gacGap C := by
  have hM := twoStateModel_prod_adm h₁ h₂
  have hg' := twoStateModel_prod_mem_goals (K := ℝ) (h := 0) (g := g) |>.2 hg
  refine h4 _ _ _ ⟨1, _, _, _, _, (twoStateModel ℝ goals₁).prod (twoStateModel ℝ goals₂), _, 0,
    g, (.s, .s), hM, hg', hs, rfl, ?_, rfl⟩ (absorb_gacGap_gacStep h2 h3)
  rw [twoStateModel_prod_valueLaw, gac_target h3 hM hg'
    (show ((twoStateModel ℝ goals₁).prod (twoStateModel ℝ goals₂)).target g
      (TwoStateSt.t, TwoStateSt.t) = true from ht)]

/-- **`ConflictC3I7Absorbing` holds** (step U17; `notes/phase-a-ip-findings.md`, Section 2.6).
Let `C` and `I` satisfy the axioms on the part of the Round domain with absorbing goals. By U16
(`absorb_separable`), the extensions `C' = absorbExt C` and `I'` have the separable form
`I' = F(∑ f(C'))` on the Round domain and satisfy (I7-S) there; `sepSum_mul_static` and
`exists_list_sum_eq` give `F(k X) = F(X) + F(k α)` for every `X ≥ α = f 1` and `k ≥ 1`, so
`G y = F(α y)` turns products into sums on `[1, ∞)` (U15,
`logOuter_extension_of_multipliers`). The model `X` (goals `{s, t}`, `{t}`) and `X × X` lie in
the absorbing part, where `C' = C` and `I' = I` (`absorbIP_val_eq`); at `s` and `(s, s)` their
profiles are `{1, γ}` and `{1, γ, γ, γ}` with `γ = γ_{C'}` ((C3), and (C4a) one step from the
point mass at 1), so (I7o) gives `F(α + 3β) = 2 F(α + β)` with `β = f γ`. With `r = β / α`,
`G(1 + 3r) = 2 G(1 + r) = G((1 + r)²)`, and `G` is strictly increasing: `1 + 3r = (1 + r)²`, so
`r = r²`, against `0 < r < 1` (`0 < γ < 1` by (C2a), (C5a) and the strict part of (C3)). Not
used: (C1a), (C6a), (CM), (I5a), (I6a).

It has no parameters; the result is `ConflictC3I7Absorbing`. -/
theorem conflictC3I7Absorbing : ConflictC3I7Absorbing := by
  rintro hQ1 ⟨C, I, -, h2, h3, h4, h5, -, -, hI1, hI2, hI3, hI4, -, -, h7⟩
  have hD := absorbClosed_absorbing
  have h2' : AxiomC2a (absorbExt C) (roundDomain ℝ) := absorbExt_axiomC2a hD h2
  have h3' : AxiomC3 (absorbExt C) (roundDomain ℝ) := absorbExt_axiomC3 hD h3
  have h4' : AxiomC4a (absorbExt C) (roundDomain ℝ) := absorbExt_axiomC4a hD h4
  have h5' : AxiomC5a (absorbExt C) (roundDomain ℝ) := absorbExt_axiomC5a hD h5
  have h7S : AxiomI7S (absorbIP C I (absorbingDomain ℝ)) (roundDomain ℝ) :=
    absorbIP_axiomI7S hD h2 h3 h4 h5 hI1 hI4 h7
  obtain ⟨f, F, hfc, hfm, hf0, hFc, hFm, hsum⟩ :=
    absorb_separable hQ1 hD h2 h3 h4 h5 hI1 hI2 hI3 hI4 h7
  set γ := gacGap (absorbExt C) with hγ
  have hγ0 : 0 < γ := gacGap_pos h2' h3' h5'
  have hγ1 : γ < 1 := gacGap_lt_one h3'
  have h01 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hγI : γ ∈ Set.Icc (0 : ℝ) 1 := ⟨hγ0.le, hγ1.le⟩
  have h1I : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hβ : 0 < f γ := hf0 ▸ hfm h01 hγI hγ0
  have hβα : f γ < f 1 := hfm hγI h1I hγ1
  have hα : 0 < f 1 := hβ.trans hβα
  -- the models `X` and `X × X` of the absorbing part, where (I7o) applies
  have hXa : Adm (absorbingDomain ℝ) (twoStateX ℝ) unitPolicy :=
    ⟨⟨twoStateX_wf ℝ, absorb_twoStateX_goalsAbsorbing⟩, twoStateModel_isPolicy _⟩
  have hPa : Adm (absorbingDomain ℝ) ((twoStateX ℝ).prod (twoStateX ℝ))
      (RoundModel.prodPolicy unitPolicy unitPolicy) :=
    ⟨⟨RoundModel.prod_wf _ _ (twoStateX_wf ℝ) (twoStateX_wf ℝ),
      absorb_prod_goalsAbsorbing absorb_twoStateX_goalsAbsorbing
        absorb_twoStateX_goalsAbsorbing⟩,
      twoStateModel_prod_isPolicy _ _⟩
  have e7 := h7 _ unitPolicy _ unitPolicy 0 .s .s hXa hXa hPa.1 (twoStateModel_oneShotAt _)
    (twoStateModel_oneShotAt _)
  rw [← absorbIP_val_eq hD h2 h3 h4 hI1 hPa, ← absorbIP_val_eq hD h2 h3 h4 hI1 hXa,
    hsum _ _ _ _ ⟨hD.wf _ hPa.1, hPa.2⟩, hsum _ _ _ _ ⟨hD.wf _ hXa.1, hXa.2⟩] at e7
  -- the profiles `{1, γ}` and `{1, γ, γ, γ}`
  have hXr : Adm (roundDomain ℝ) (twoStateX ℝ) unitPolicy := ⟨twoStateX_wf ℝ, hXa.2⟩
  have hPr := twoStateModel_prod_adm (twoStateX_wf ℝ) (twoStateX_wf ℝ)
  have v1 : (absorbExt C).val (twoStateX ℝ) unitPolicy 0 .both .s = 1 :=
    gac_target h3' hXr (by decide) rfl
  have vγ : (absorbExt C).val (twoStateX ℝ) unitPolicy 0 .tOnly .s = γ :=
    absorb_twoState_val h2' h3' h4' (twoStateX_wf ℝ) (by decide) rfl rfl
  have w1 : (absorbExt C).val ((twoStateX ℝ).prod (twoStateX ℝ))
      (RoundModel.prodPolicy unitPolicy unitPolicy) 0 (.both, .both) (.s, .s) = 1 :=
    gac_target h3' hPr (twoStateModel_prod_mem_goals.2 (by decide)) rfl
  have w2 : ∀ g : TwoStateGoal × TwoStateGoal, g ≠ (.both, .both) → g.1 ∈ [.both, .tOnly] →
      g.2 ∈ [.both, .tOnly] → (absorbExt C).val ((twoStateX ℝ).prod (twoStateX ℝ))
      (RoundModel.prodPolicy unitPolicy unitPolicy) 0 g (.s, .s) = γ := by
    rintro ⟨g₁, g₂⟩ hne hg₁ hg₂
    refine absorb_twoState_prod_val h2' h3' h4' (twoStateX_wf ℝ) (twoStateX_wf ℝ) ⟨hg₁, hg₂⟩
      ?_ ?_
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg₁ hg₂
      rcases hg₁ with rfl | rfl <;> rcases hg₂ with rfl | rfl <;>
        first | exact absurd rfl hne | rfl
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg₁ hg₂
      rcases hg₁ with rfl | rfl <;> rcases hg₂ with rfl | rfl <;> rfl
  have eP : ((((twoStateX ℝ).prod (twoStateX ℝ)).goals 0).map fun g => f ((absorbExt C).val
      ((twoStateX ℝ).prod (twoStateX ℝ)) (RoundModel.prodPolicy unitPolicy unitPolicy) 0 g
      (.s, .s))).sum = f 1 + 3 * f γ := by
    change (([(TwoStateGoal.both, TwoStateGoal.both), (.both, .tOnly), (.tOnly, .both),
      (.tOnly, .tOnly)] : List (TwoStateGoal × TwoStateGoal)).map _).sum = _
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, w1,
      w2 (.both, .tOnly) (by decide) (by decide) (by decide),
      w2 (.tOnly, .both) (by decide) (by decide) (by decide),
      w2 (.tOnly, .tOnly) (by decide) (by decide) (by decide)]
    ring
  have eX : (((twoStateX ℝ).goals 0).map fun g =>
      f ((absorbExt C).val (twoStateX ℝ) unitPolicy 0 g .s)).sum = f 1 + f γ := by
    change (([TwoStateGoal.both, .tOnly] : List TwoStateGoal).map _).sum = _
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, v1, vγ, add_zero]
  rw [eP, eX] at e7
  -- the outer function on `[f 1, ∞)`: `G y = F (f 1 · y)` turns products into sums
  set G : ℝ → ℝ := fun y => F (f 1 * y) with hG
  have hpos : ∀ y ∈ Set.Ici (1 : ℝ), f 1 * y ∈ Set.Ioi (0 : ℝ) := fun y hy =>
    mul_pos hα (zero_lt_one.trans_le hy)
  have hGc : ContinuousOn G (Set.Ici 1) :=
    hFc.comp (continuousOn_const.mul continuousOn_id) hpos
  have hGm : StrictMonoOn G (Set.Ici 1) := fun a ha b hb hab =>
    hFm (hpos a ha) (hpos b hb) (mul_lt_mul_of_pos_left hab hα)
  have hmul : ∀ k : ℕ, 1 ≤ k → ∀ y : ℝ, 1 ≤ y → G (k * y) = G y + G k := by
    intro k hk y hy
    obtain ⟨vs, hvs, hsumvs⟩ := exists_list_sum_eq h2' h3' h5' hfc hfm hf0
      (X := f 1 * y) (le_mul_of_one_le_right hα.le hy)
    have e := sepSum_mul_static h2' h3' h4' h5' hf0 hsum h7S
      (fun v hv => Or.inl (hvs v hv)) hk
    rw [hsumvs] at e
    simp only [hG]
    rw [show f 1 * (k * y) = k * (f 1 * y) by ring, e, mul_comm (f 1) (k : ℝ)]
  obtain ⟨L, -, hLmul, hLG⟩ := logOuter_extension_of_multipliers hGc hGm hmul
  -- `1 + 3 r = (1 + r)²` with `0 < r < 1`
  set r := f γ / f 1 with hr
  have hr0 : 0 < r := div_pos hβ hα
  have hr1 : r < 1 := (div_lt_one hα).2 hβα
  have e3 : G (1 + 3 * r) = F (f 1 + 3 * f γ) := by
    simp only [hG, hr]
    congr 1
    field_simp
  have e1 : G (1 + r) = F (f 1 + f γ) := by
    simp only [hG, hr]
    congr 1
    field_simp
  have h1r : (1 : ℝ) ≤ 1 + r := by linarith
  have hsq : G ((1 + r) * (1 + r)) = G (1 + 3 * r) := by
    rw [← hLG _ (one_le_mul_of_one_le_of_one_le h1r h1r),
      hLmul _ _ (by linarith) (by linarith), hLG _ h1r, e1, e3, e7]
  have := hGm.injOn (Set.mem_Ici.2 (one_le_mul_of_one_le_of_one_le h1r h1r))
    (Set.mem_Ici.2 (by linarith : (1 : ℝ) ≤ 1 + 3 * r)) hsq
  nlinarith

/-! ### (L3b) against the monotonicity part of (L2): the models `M(q)` (step W16) -/

/-- **The states of the models `M(q)`** (`notes/phase-a-ptl-findings.md`, Section 5.5): the start
state `r` and the terminal states `c` and `d`.

The result is the type of the three states; its constructors are below. -/
inductive L3bState : Type
  /-- the start state, which moves to `c` or to `d` -/
  | r
  /-- the terminal state reached from `r` with probability `q` -/
  | c
  /-- the terminal state reached from `r` with probability `1 − q` -/
  | d
  deriving DecidableEq

/-- **The goal labels of the models `M(q)`**: the goals `g₁ = {r, c, d}` and `g₂ = {r, c}`, with
the sets of `l3bTarget`.

The result is the type of the two labels; its constructors are below. -/
inductive L3bGoal : Type
  /-- the goal `g₁ = {r, c, d}` of all states -/
  | all
  /-- the goal `g₂ = {r, c}` -/
  | rc
  deriving DecidableEq

/-- **The set of states of each goal label of the models `M(q)`**: `all` is `{r, c, d}`, `rc` is
`{r, c}`.

* `g`: the goal label
* `x`: the state

The result is `true` if `x` lies in the goal `g`. -/
def l3bTarget (g : L3bGoal) (x : L3bState) : Bool :=
  match g with
  | .all => true
  | .rc => decide (x ≠ .d)

/-- **The model `M(q)`** (`notes/phase-a-ptl-findings.md`, Section 5.5): one human, the single
action `()` for the robot and for the human; the state `r` moves to `c` with probability `q` and
to `d` with probability `1 − q`; `c` and `d` are terminal; the ranks are 1 at `r` and 0 at `c`
and `d`; the human has the goals `g₁ = {r, c, d}` and `g₂ = {r, c}` (`l3bTarget`); every believed
behaviour, under each goal and without a goal, is the point mass on the joint action `[()]`; the
weight is the counting measure on the three states. It lies in the Round domain for
`0 ≤ q ≤ 1` (`l3bModel_wf`).

* `K`: the scalars
* `[Ring K]`: `K` is a ring (for the weight `1 − q`)
* `q`: the probability of the move from `r` to `c`

The result is a model of the Round domain as a type, with one human, the states `L3bState` and
the goal labels `L3bGoal`. -/
def l3bModel (K : Type) [Ring K] (q : K) : RoundModel 1 L3bState Unit Unit L3bGoal K where
  terminal x := match x with
    | .r => false
    | _ => true
  robotMenu _ := [()]
  humanMenu _ _ := [()]
  trans x _ _ := match x with
    | .r => ⟨[(.c, q), (.d, 1 - q)]⟩
    | _ => FinDist.zero
  rank x := match x with
    | .r => 1
    | _ => 0
  goals _ := [.all, .rc]
  target := l3bTarget
  cond _ _ _ := FinDist.pure [()]
  joint _ := FinDist.pure [()]
  weight := countingWeight [.r, .c, .d]

/-- **`M(q)` lies in the Round domain** for `0 ≤ q ≤ 1`: the menus are `[()]`, the step from `r`
is a probability law on `c` and `d`, which lowers the rank from 1 to 0, every believed behaviour
is a joint law, and the goal `g₁` covers every state.

* `K`: the scalars (implicit)
* `[Ring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: `K` is an ordered ring
* `q`: the probability of the move from `r` to `c` (implicit)
* `hq0`: `0 ≤ q`
* `hq1`: `q ≤ 1`

The result is `(l3bModel K q).WF`. -/
theorem l3bModel_wf {K : Type} [Ring K] [PartialOrder K] [IsOrderedRing K] {q : K}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : (l3bModel K q).WF := by
  have hj : (l3bModel K q).toRoundForm.IsJoint fun _ => FinDist.pure [()] :=
    (l3bModel K q).toRoundForm.isJoint_pure_singleton (a := fun _ => ())
      fun _ _ => List.mem_singleton.2 rfl
  refine ⟨⟨fun _ _ => ⟨List.cons_ne_nil _ _, List.nodup_singleton _⟩,
    fun _ _ _ => ⟨List.cons_ne_nil _ _, List.nodup_singleton _⟩, ?_, ?_⟩,
    fun _ => by simp [l3bModel], fun _ _ _ => hj, hj, fun _ _ => ⟨.all, by simp [l3bModel], rfl⟩⟩
  · rintro (_ | _ | _) hs ar _ as _
    · exact FinDist.isProb_pair _ _ hq0 hq1
    all_goals simp [l3bModel] at hs
  · rintro (_ | _ | _) hs ar _ as _ y hy
    · obtain ⟨w, hw, -⟩ := hy
      simp only [l3bModel, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hw
      rcases hw with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [l3bModel]
    all_goals simp [l3bModel] at hs

/-- **`M(q)` is admissible under `unitPolicy`** for `0 ≤ q ≤ 1`: it lies in the Round domain
(`l3bModel_wf`) and the policy of the one action is a policy of `M(q)`.

* `K`: the scalars (implicit)
* `[Ring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: `K` is an ordered ring
* `q`: the probability of the move from `r` to `c` (implicit)
* `hq0`: `0 ≤ q`
* `hq1`: `q ≤ 1`

The result is `Adm (roundDomain K) (l3bModel K q) unitPolicy`. -/
theorem l3bModel_adm {K : Type} [Ring K] [PartialOrder K] [IsOrderedRing K] {q : K}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : Adm (roundDomain K) (l3bModel K q) unitPolicy :=
  ⟨l3bModel_wf hq0 hq1, unitPolicy_isPolicy _ fun _ => rfl⟩

/-- **The two plays of `M(q)` from `r`**: for `q ≠ 0` and `q ≠ 1`, both `[c]` and `[d]` are plays
from `r`, since under the one joint action each of `c` and `d` has a weight other than 0.

* `K`: the scalars (implicit)
* `[Ring K]`: `K` is a ring
* `q`: the probability of the move from `r` to `c` (implicit)
* `hq0`: `q ≠ 0`
* `hq1`: `q ≠ 1`

The result is the conjunction of `(l3bModel K q).IsPlay .r [.c]` and
`(l3bModel K q).IsPlay .r [.d]`. -/
theorem l3bModel_isPlay {K : Type} [Ring K] {q : K} (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    (l3bModel K q).IsPlay .r [.c] ∧ (l3bModel K q).IsPlay .r [.d] := by
  have hj : (l3bModel K q).JointAction .r [()] :=
    ⟨rfl, by simp, fun h a ha => by
      have : h = 0 := Subsingleton.elim _ _
      subst this
      simp [l3bModel]⟩
  refine ⟨⟨rfl, ⟨(), List.mem_singleton.2 rfl, [()], hj, q, by simp [l3bModel], hq0⟩, rfl⟩,
    ⟨rfl, ⟨(), List.mem_singleton.2 rfl, [()], hj, 1 - q, by simp [l3bModel], ?_⟩, rfl⟩⟩
  exact sub_ne_zero.2 (Ne.symm hq1)

/-- **The law of the rest of the trajectory of `M(q)` from `r`**, under `unitPolicy` and the
believed behaviour `joint`: the rest `[c]` with weight `q` and the rest `[d]` with weight `1 − q`.

* `K`: the scalars (implicit)
* `[Ring K]`: `K` is a ring
* `q`: the probability of the move from `r` to `c`

The result is the equation
`(l3bModel K q).restLaw unitPolicy (l3bModel K q).joint .r = ⟨[([.c], q), ([.d], 1 - q)]⟩`. -/
theorem l3bModel_restLaw {K : Type} [Ring K] (q : K) :
    (l3bModel K q).restLaw unitPolicy (l3bModel K q).joint .r =
      ⟨[([.c], q), ([.d], 1 - q)]⟩ := by
  show (l3bModel K q).restLawAux unitPolicy _ 1 .r = _
  simp [RoundForm.restLawAux, RoundForm.stepLaw, l3bModel, unitPolicy, FinDist.bind,
    FinDist.pure, FinDist.map]

/-- **The law of a value of the rest of the trajectory of `M(q)` from `r`**: `q δ_{v [c]} +
(1 − q) δ_{v [d]}`, by `l3bModel_restLaw`.

* `K`: the scalars (implicit)
* `[Ring K]`: `K` is a ring
* `q`: the probability of the move from `r` to `c`
* `v`: the value of a rest of a trajectory

The result is the equation `valueLaw ((l3bModel K q).restLaw unitPolicy (l3bModel K q).joint .r) v
= Finsupp.single (v [.c]) q + Finsupp.single (v [.d]) (1 - q)`. -/
theorem l3bModel_valueLaw {K : Type} [Ring K] (q : K) (v : List L3bState → K) :
    valueLaw ((l3bModel K q).restLaw unitPolicy (l3bModel K q).joint .r) v =
      Finsupp.single (v [.c]) q + Finsupp.single (v [.d]) (1 - q) := by
  rw [l3bModel_restLaw, valueLaw]
  exact FinDist.toFinsupp_pair _ _ _ _

/-- **The profiles of capabilities in `M(q)`** (`notes/phase-a-ptl-findings.md`, Section 5.5):
under (C2a) and (C3w), for `0 ≤ q ≤ 1`, the profile of the human `0` under `unitPolicy` is
`{1, 1}` at `r` and at `c`, which lie in both goals ((C3w)), and `{1, 0}` at `d`, a terminal state
outside `g₂` ((C2a)).

* `K`: the scalars (implicit)
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `C`: the object of the goal-attainment capability on the Round domain (implicit)
* `hC2`: (C2a) for `C` on the Round domain
* `hC3`: (C3w) for `C` on the Round domain
* `q`: the probability of the move from `r` to `c` (implicit)
* `hq0`: `0 ≤ q`
* `hq1`: `q ≤ 1`

The result is the conjunction: `capProfile C (l3bModel K q) unitPolicy 0 x` is `{1, 1}` for every
state `x ≠ d`, and `{1, 0}` at `d`. -/
theorem l3bModel_capProfile {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {C : RoundGACObject K} (hC2 : AxiomC2a C (roundDomain K))
    (hC3 : AxiomC3w C (roundDomain K)) {q : K} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (∀ x, x ≠ L3bState.d →
      capProfile C (l3bModel K q) unitPolicy 0 x = (([1, 1] : List K) : Multiset K)) ∧
    capProfile C (l3bModel K q) unitPolicy 0 .d = (([1, 0] : List K) : Multiset K) := by
  have hA := l3bModel_adm hq0 hq1
  have one_all : ∀ x, C.val (l3bModel K q) unitPolicy 0 .all x = 1 := fun x =>
    (hC3 _ _ 0 _ _ hA (by simp [l3bModel])).1 rfl
  refine ⟨fun x hx => ?_, ?_⟩
  · have : C.val (l3bModel K q) unitPolicy 0 .rc x = 1 :=
      (hC3 _ _ 0 _ _ hA (by simp [l3bModel])).1 (by simp [l3bModel, l3bTarget, hx])
    show (([C.val (l3bModel K q) unitPolicy 0 .all x,
      C.val (l3bModel K q) unitPolicy 0 .rc x] : List K) : Multiset K) = _
    rw [one_all, this]
  · have : C.val (l3bModel K q) unitPolicy 0 .rc .d = 0 := by
      rw [hC2 _ _ 0 _ _ hA (by simp [l3bModel]), RoundForm.reachProb,
        RoundModel.trajRestLaw_terminal rfl]
      simp [l3bModel, l3bTarget]
    show (([C.val (l3bModel K q) unitPolicy 0 .all .d,
      C.val (l3bModel K q) unitPolicy 0 .rc .d] : List K) : Multiset K) = _
    rw [one_all, this]

/-- **The law of `T` at `r` in `M(q)` is realised** (`notes/phase-a-ptl-findings.md`,
Section 5.5): for `0 ≤ q ≤ 1`, the law `q δ_X + (1 − q) δ_Y`, with `X = T(r, [c])` and
`Y = T(r, [d])` in `M(q)` for the human `0` under `unitPolicy`, and the value of `L` at `r` are
related by `LPAt` on the Round domain.

* `K`: the scalars (implicit)
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `T`: the object of trajectory-specific aggregate power on the Round domain
* `L`: the object of long-term aggregate power on the Round domain
* `q`: the probability of the move from `r` to `c` (implicit)
* `hq0`: `0 ≤ q`
* `hq1`: `q ≤ 1`

The result is `LPAt T L (roundDomain K) ℓ (L.val (l3bModel K q) unitPolicy [0] .r)`, where `ℓ` is
`Finsupp.single X q + Finsupp.single Y (1 - q)`. -/
theorem l3bModel_lpAt {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (T : RoundTPObject K) (L : RoundLPObject K) {q : K} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    LPAt T L (roundDomain K)
      (Finsupp.single (T.val (l3bModel K q) unitPolicy [0] .r [.c]) q +
        Finsupp.single (T.val (l3bModel K q) unitPolicy [0] .r [.d]) (1 - q))
      (L.val (l3bModel K q) unitPolicy [0] .r) :=
  ⟨1, _, _, _, _, _, _, [0], .r, l3bModel_adm hq0 hq1, List.nodup_singleton 0,
    List.cons_ne_nil _ _, l3bModel_valueLaw _ _, rfl⟩

/-- **The core of the conflict of (L3b)** (`notes/phase-a-ptl-findings.md`, Section 5.5): if
`X = T(r, [c])` and `Y = T(r, [d])` are the same in `M(3/4)` and in `M(1/4)`, and the value `L(q)`
of `L` at `r` is smaller for `q = 1/4` than for `q = 3/4`, then (L3b) fails. (L3b) with
`ν₁ = δ_Y`, `x₁ = X`, `ν₂ = δ_X`, `x₂ = Y`, `z = 1/4`, `z′ = 3/4` reads the four laws `ℓ(1/4)`,
`ℓ(3/4)`, `ℓ(3/4)`, `ℓ(1/4)` of `l3bModel_lpAt` and gives `L(1/4) < L(3/4) ↔ L(3/4) < L(1/4)`.
Used by `ConflictL3bRaises`; the values of `T` and `L` are those of the human `0` under
`unitPolicy`.

* `K`: the scalars (implicit)
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `T`: the object of trajectory-specific aggregate power on the Round domain (implicit)
* `L`: the object of long-term aggregate power on the Round domain (implicit)
* `hX`: `T(r, [c])` is the same in `M(3/4)` and in `M(1/4)`
* `hY`: `T(r, [d])` is the same in `M(3/4)` and in `M(1/4)`
* `hlt`: `L(r)` in `M(1/4)` is less than `L(r)` in `M(3/4)`
* `hL3`: (L3b) for `T` and `L` on the Round domain

The result is `False`. -/
theorem l3bCore {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {T : RoundTPObject K} {L : RoundLPObject K}
    (hX : T.val (l3bModel K (3 / 4)) unitPolicy [0] .r [.c] =
      T.val (l3bModel K (1 / 4)) unitPolicy [0] .r [.c])
    (hY : T.val (l3bModel K (3 / 4)) unitPolicy [0] .r [.d] =
      T.val (l3bModel K (1 / 4)) unitPolicy [0] .r [.d])
    (hlt : L.val (l3bModel K (1 / 4)) unitPolicy [0] .r <
      L.val (l3bModel K (3 / 4)) unitPolicy [0] .r)
    (hL3 : AxiomL3b T L (roundDomain K)) : False := by
  set X := T.val (l3bModel K (1 / 4)) unitPolicy [0] .r [.c]
  set Y := T.val (l3bModel K (1 / 4)) unitPolicy [0] .r [.d]
  set v₁ := L.val (l3bModel K (1 / 4)) unitPolicy [0] .r
  set v₃ := L.val (l3bModel K (3 / 4)) unitPolicy [0] .r
  have ℓ₁ : LPAt T L (roundDomain K)
      (Finsupp.single X (1 / 4) + Finsupp.single Y (1 - 1 / 4)) v₁ :=
    l3bModel_lpAt T L (by norm_num) (by norm_num)
  have ℓ₃ : LPAt T L (roundDomain K)
      (Finsupp.single X (3 / 4) + Finsupp.single Y (1 - 3 / 4)) v₃ := by
    have h := l3bModel_lpAt T L (q := 3 / 4) (by norm_num) (by norm_num)
    rwa [hX, hY] at h
  -- (L3b) with `ν₁ = δ_Y`, `x₁ = X`, `ν₂ = δ_X`, `x₂ = Y`, `z = 1/4`, `z' = 3/4`
  have key := hL3 (Finsupp.single Y 1) (Finsupp.single X 1) X Y (1 / 4) (3 / 4) v₁ v₃ v₃ v₁
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by convert ℓ₁ using 1; rw [Finsupp.smul_single, smul_eq_mul, mul_one, add_comm])
    (by
      convert ℓ₃ using 1
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      norm_num)
    (by convert ℓ₃ using 1; rw [Finsupp.smul_single, smul_eq_mul, mul_one, add_comm])
    (by
      convert ℓ₁ using 1
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      norm_num)
  exact lt_asymm hlt (key.1 hlt)

/-- **The conflict of (L3b) with the monotonicity part of (L2)** [proved;
`notes/phase-a-ptl-findings.md`, Sections 5.5 and 6.5].  On the Round domain, over every linearly
ordered field, no capability, individual power, aggregate, trajectory-specific and long-term power
satisfy (C2a), (C3w), (I1a), (I2a), (P1a), (P2a), (T1a), (T2a), `LPRaises` (part of (L2a), (L2b)
and (L2c)) and (L3b).  The models `M(1/4)` and `M(3/4)` (`l3bModel`) suffice.  The profiles are
`{1, 1}` at `r` and `c` and `{1, 0}` at `d` for every `q` (`l3bModel_capProfile`); so by (I1a) and
(P1a) the powers do not depend on `q`, by (I2a) and (P2a) `P(d) < P(c)`, by (T1a) `X = T(r, [c])`
and `Y = T(r, [d])` do not depend on `q`, and by (T2a) `Y < X`.  The law `ℓ(3/4)` at `r` arises
from `ℓ(1/4)` by moving the mass `1/2` from `Y` to `X`, so `L(1/4) < L(3/4)` by `LPRaises`, which
(L3b) forbids (`l3bCore`).  (L3b) compares two different mixtures as their common weight `z`
moves, an order that expected utility does not keep.  Of (I2a), (P2a) and (T2a) only the
monotonicity parts are used (`IPIncreasing`, `PPIncreasing`, the first part of `AxiomT2a`).

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field

The result: no capability `C`, individual power `I`, aggregate `P`, trajectory-specific power `T`
and long-term power `L` on the Round domain over `K` satisfy (C2a), (C3w), (I1a), (I2a), (P1a),
(P2a), (T1a), (T2a), `LPRaises` and (L3b) together. -/
theorem ConflictL3bRaises (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    ¬ ∃ (C : RoundGACObject K) (I : RoundIPObject K) (P : RoundPPObject K)
      (T : RoundTPObject K) (L : RoundLPObject K),
      AxiomC2a C (roundDomain K) ∧ AxiomC3w C (roundDomain K) ∧
      AxiomI1a C I (roundDomain K) ∧ AxiomI2a C I (roundDomain K) ∧
      AxiomP1a I P (roundDomain K) ∧ AxiomP2a I P (roundDomain K) ∧
      AxiomT1a P T (roundDomain K) ∧ AxiomT2a P T (roundDomain K) ∧
      LPRaises T L (roundDomain K) ∧ AxiomL3b T L (roundDomain K) := by
  rintro ⟨C, I, P, T, L, hC2, hC3, hI1, hI2, hP1, hP2, hT1, hT2, hLR, hL3⟩
  -- the two models `M(1/4)` and `M(3/4)`
  have h₁0 : (0 : K) ≤ 1 / 4 := by norm_num
  have h₁1 : (1 / 4 : K) ≤ 1 := by norm_num
  have h₃0 : (0 : K) ≤ 3 / 4 := by norm_num
  have h₃1 : (3 / 4 : K) ≤ 1 := by norm_num
  set M₁ := l3bModel K (1 / 4)
  set M₃ := l3bModel K (3 / 4)
  have hA₁ : Adm (roundDomain K) M₁ unitPolicy := l3bModel_adm h₁0 h₁1
  have hA₃ : Adm (roundDomain K) M₃ unitPolicy := l3bModel_adm h₃0 h₃1
  obtain ⟨cap₁, cap₁d⟩ := l3bModel_capProfile hC2 hC3 h₁0 h₁1
  obtain ⟨cap₃, cap₃d⟩ := l3bModel_capProfile hC2 hC3 h₃0 h₃1
  -- (I1a): the profile `{1, 1}` at `r` and `c` in both models gives one power, `{1, 0}` at `d`
  have ipAt : ∀ {q : K} (x : L3bState), Adm (roundDomain K) (l3bModel K q) unitPolicy →
      IPAt C I (roundDomain K) (capProfile C (l3bModel K q) unitPolicy 0 x)
        (I.val (l3bModel K q) unitPolicy 0 x) :=
    fun x hA => ⟨1, _, _, _, _, _, _, 0, x, hA, rfl, rfl⟩
  have I_eq : ∀ x, x ≠ L3bState.d →
      I.val M₃ unitPolicy 0 x = I.val M₁ unitPolicy 0 x ∧
      I.val M₁ unitPolicy 0 x = I.val M₁ unitPolicy 0 .c := by
    intro x hx
    refine ⟨hI1 _ _ _ (ipAt x hA₃) ?_, hI1 _ _ _ (ipAt x hA₁) ?_⟩
    · rw [cap₃ x hx, ← cap₁ x hx]
      exact ipAt x hA₁
    · rw [cap₁ x hx, ← cap₁ .c (by decide)]
      exact ipAt .c hA₁
  have I_d : I.val M₃ unitPolicy 0 .d = I.val M₁ unitPolicy 0 .d := by
    refine hI1 _ _ _ (ipAt .d hA₃) ?_
    rw [cap₃d, ← cap₁d]
    exact ipAt .d hA₁
  -- the monotone part of (I2a): `{1, 0}` at `d` has less power than `{1, 1}` at `c`
  have I_lt : I.val M₁ unitPolicy 0 .d < I.val M₁ unitPolicy 0 .c := by
    refine hI2.1 {1} 0 1 _ _ ?_ ?_ zero_lt_one
    · have h := ipAt (q := 1 / 4) .d hA₁
      rw [cap₁d] at h
      convert h using 1
      exact Multiset.coe_eq_coe.2 (List.Perm.swap _ _ _)
    · have h := ipAt (q := 1 / 4) .c hA₁
      rwa [cap₁ .c (by decide)] at h
  -- (P1a) and the monotone part of (P2a), with the one human counted
  have ppAt : ∀ {q : K} (x : L3bState), Adm (roundDomain K) (l3bModel K q) unitPolicy →
      PPAt I P (roundDomain K) (I.val (l3bModel K q) unitPolicy 0 x ::ₘ 0)
        (P.val (l3bModel K q) unitPolicy [0] x) :=
    fun x hA => ⟨1, _, _, _, _, _, _, [0], x, hA, List.nodup_singleton 0,
      List.cons_ne_nil _ _, rfl, rfl⟩
  have P_eq : ∀ x, P.val M₃ unitPolicy [0] x = P.val M₁ unitPolicy [0] x := by
    intro x
    refine hP1 _ _ _ (ppAt x hA₃) ?_
    by_cases hx : x = .d
    · subst hx
      rw [I_d]
      exact ppAt .d hA₁
    · rw [(I_eq x hx).1]
      exact ppAt x hA₁
  have P_lt : P.val M₁ unitPolicy [0] .d < P.val M₁ unitPolicy [0] .c :=
    hP2.1 0 _ _ _ _ (ppAt .d hA₁) (ppAt .c hA₁) I_lt
  -- (T1a): `X = T(r, [c])` and `Y = T(r, [d])` are the same in both models; (T2a): `Y < X`
  have play₁ := l3bModel_isPlay (K := K) (q := 1 / 4) (by norm_num) (by norm_num)
  have play₃ := l3bModel_isPlay (K := K) (q := 3 / 4) (by norm_num) (by norm_num)
  have tpAt : ∀ {q : K} (rest : List L3bState), Adm (roundDomain K) (l3bModel K q) unitPolicy →
      (l3bModel K q).IsPlay .r rest →
      TPAt P T (roundDomain K) (ppSeq P (l3bModel K q) unitPolicy [0] .r rest)
        (T.val (l3bModel K q) unitPolicy [0] .r rest) :=
    fun rest hA hp => ⟨1, _, _, _, _, _, _, [0], .r, rest, hA, List.nodup_singleton 0,
      List.cons_ne_nil _ _, hp, rfl, rfl⟩
  have seq : ∀ rest, ppSeq P M₃ unitPolicy [0] .r rest = ppSeq P M₁ unitPolicy [0] .r rest :=
    fun rest => List.map_congr_left fun x _ => P_eq x
  have hX : T.val M₃ unitPolicy [0] .r [.c] = T.val M₁ unitPolicy [0] .r [.c] := by
    refine hT1 _ _ _ (tpAt [.c] hA₃ play₃.1) ?_
    rw [seq]
    exact tpAt [.c] hA₁ play₁.1
  have hY : T.val M₃ unitPolicy [0] .r [.d] = T.val M₁ unitPolicy [0] .r [.d] := by
    refine hT1 _ _ _ (tpAt [.d] hA₃ play₃.2) ?_
    rw [seq]
    exact tpAt [.d] hA₁ play₁.2
  have hYX : T.val M₁ unitPolicy [0] .r [.d] < T.val M₁ unitPolicy [0] .r [.c] :=
    hT2.1 [P.val M₁ unitPolicy [0] .r] [] _ _ _ _ (tpAt [.d] hA₁ play₁.2)
      (tpAt [.c] hA₁ play₁.1) P_lt
  -- `LPRaises`: `ℓ(3/4)` arises from `ℓ(1/4)` by moving the mass `1/2` from `Y` to `X`
  have ℓ₃ := l3bModel_lpAt T L h₃0 h₃1
  rw [hX, hY] at ℓ₃
  refine l3bCore hX hY (hLR _ _ _ _ (l3bModel_lpAt T L h₁0 h₁1) ℓ₃
    ⟨Finsupp.single (T.val M₁ unitPolicy [0] .r [.c]) (1 / 4) +
      Finsupp.single (T.val M₁ unitPolicy [0] .r [.d]) (1 / 4), 1 / 2, _, _,
      by norm_num, hYX, ?_, ?_⟩) hL3
  · rw [add_assoc, ← Finsupp.single_add]
    norm_num
    rfl
  · rw [add_right_comm, ← Finsupp.single_add]
    norm_num

end SafeAgents

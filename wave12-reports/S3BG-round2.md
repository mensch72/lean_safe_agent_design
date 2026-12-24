# S3BG, round 2: the worked example over ℚ (Checkpoint 3): laws, the paper's quantities
New files `Trial/Examples/PowerRoundWF.lean`, `Trial/Examples/PowerRoundPaper.lean`; changed
(docstrings only) `PowerCount.lean`, `PowerRound.lean`. No `sorry`; no library file changed.
For `Trial.lean`: `import Trial.Examples.PowerRoundWF`, `import Trial.Examples.PowerRoundPaper`.
## Items
- **proved** `model_wf : model.WF` (`PowerRoundWF.lean`): the laws of the model with coverage
  (G1); by hand lemmas (`jointAction_pair`, `form_wf`, `unif_isPolicy`, `aim_isPolicy`) and the
  library's `RoundForm.prodJoint_isJoint`. **proved** `game_wf : game.WF` (`toGame_wf`).
- **proved** `paper_eq7` (`PowerRoundPaper.lean`): the paper's Bellman equation (7) in the form
  `−2^(−L(s)) = −2^(−ηP(s)) + 1(s ∉ 𝒮^⊤) γ_r E(−2^(−L(s′)))` at all 8 states, ζ = ξ = η = 1.
- **proved** `countAction_s0`: `2^(−Q_r(s0, a_r)) = 803320486711163/221416139862400` for both
  actions (the robot's help does not change the law of the next state under `π⁰_H`).
- **proved** `powerLawWeight_s0`: the paper's power-law policy (5) at `s0`, β_r = 1, is
  (1/2, 1/2), which is what `πr` plays at `s0`. **proved** `countAction_congr`.
- **done** (item 4): the docstring of `countPower` names `RoundGACObject.powerCount` /
  `listPowSum` of `Trial/Power/IPPointwise.lean` (bridging lemma on the other side).
- The dictionary to the paper (module docstring of `PowerRoundPaper.lean`): `2^(I_h) = X_h`
  (`countPower`), `2^(−P) = Y` (`countAggregate`, ξ = a), `2^(−L) = W` (`countLongTerm`, η = b,
  ρ = 1). So the tables of round 1 are the paper's values in this form. `I_h`, `P`, `L` themselves
  are logarithms of rationals (e.g. `I_0(s0) = ld (28879/16000)`); not stated in Lean [open].
## New definitions that carry meaning (for review, plan rule 37)
```lean
def countAction [Field K] (M : RoundModel n St Ar Ah Γ K) (πr : St → FinDist K Ar)
    (C : Fin n → Γ → St → K) (ζ a b : ℕ) (who : List (Fin n)) (γ : K) (s : St) (ar : Ar) : K :=
  ((M.joint s).bind fun as => M.trans s ar as).expect (countLongTerm M πr C ζ a b who γ)
def powerLawWeight [Field K] (M : RoundModel n St Ar Ah Γ K) (πr : St → FinDist K Ar)
    (C : Fin n → Γ → St → K) (ζ a b : ℕ) (who : List (Fin n)) (γ : K) (β : ℕ) (s : St)
    (ar : Ar) : K :=
  (countAction M πr C ζ a b who γ s ar ^ β)⁻¹ /
    ((M.robotMenu s).map fun ar' => (countAction M πr C ζ a b who γ s ar' ^ β)⁻¹).sum
```
(both in the namespace `SafeAgents.PowerCount`; the names were searched in the repository first).
## Checks
- `leancheck Trial/Examples/PowerRoundWF.lean: rc=0 errors=0 warnings=0 seconds=7`;
  `leancheck Trial/Examples/PowerRoundPaper.lean: rc=0 errors=0 warnings=0 seconds=14`;
  `leancheck Trial/Examples/PowerCount.lean: rc=0 errors=0 warnings=0 seconds=5`.
- `lake build Trial.Examples.PowerCount Trial.Examples.PowerRound Trial.Examples.PowerRoundWF
  Trial.Examples.PowerRoundPaper`: completed successfully, no warning.
- `#print axioms` of `model_wf`, `game_wf`, `paper_eq7`, `countAction_s0`, `powerLawWeight_s0`:
  `[propext, Classical.choice, Quot.sound]`.
## Which results rest on kernel evaluation (`decide +kernel`)
- Every numerical value: `game_closed`, `states_length`, `round_mem_states`, `cap_val` (and the
  six `cap_s0_*` through it), `countPower_*`, `countAggregate_*`, `countLongTerm_*`,
  `countLongTerm_bellman_s0`, `paper_eq7`, `countAction_s0`, `powerLawWeight_s0`.
- In `model_wf`: the finite checks of `form_wf` (`trans_prob`, `rank_lt`) and of the two
  policy lemmas. Not by evaluation: `cap_eq_capTab` (`gac_eq_table`), the congruence lemmas,
  the joint laws (`prodJoint_isJoint`), `game_wf` (`toGame_wf`).
## What the criterion "one worked example over ℚ with exact numbers" still lacks
1. Nothing for the levels C, I, P, L at the count level: values, laws and equation (7) are proved.
2. The definitions `countPower`, `countAggregate`, `countLongTerm`, `countAction`,
   `powerLawWeight` are trial definitions; the criterion is met in the library only when they
   (or those of S3BB/S3BC, with bridging lemmas) are accepted and the files move.
3. Not covered: the level T as a value per trajectory (only inside `W`); the trajectory count
   `V_h` of task 3.2 (b) (S3BB); the robot's policy solved self-consistently at all states
   (`πr` is given; it equals the power-law policy at `s0` only); the model's `ProbAtDraws`
   (needed for `toGame_inRoundDomain`, i.e. membership of the image in `roundDomain ℚ`).
## Points for the user's review
- The exponent settings (ζ, a, b) ∈ {(1,1,1), (2,1,1), (1,2,1), (1,1,2)} and β_r = 1 were chosen
  without a ruling (112); unchanged.
- In this model the robot's action is irrelevant under `π⁰_H`; an example in which the
  power-law policy is not uniform needs another transition kernel (a variant, not made).
## Proposed rows
- `NAMES.md`, `Trial/README.md`: `PowerRound.model_wf`, `game_wf` | proved; `PowerCount.countAction`,
  `.powerLawWeight` | trial, for review; `PowerRound.paper_eq7`, `countAction_s0`,
  `powerLawWeight_s0` | proved.
## Next round
`ProbAtDraws` and `toGame_inRoundDomain`; a variant in which the robot's action matters.

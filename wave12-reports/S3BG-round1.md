# S3BG, round 1: one worked example over ℚ with exact numbers (Checkpoint 3)

Files (new): `Trial/Examples/PowerCount.lean` (133 lines), `Trial/Examples/PowerRound.lean`.
No `sorry`; no library file changed. Import lines for `Trial.lean`:
`import Trial.Examples.PowerCount`, `import Trial.Examples.PowerRound`.

## Items
- **proved** `cap_val` (`PowerRound.lean`): `C_h^g(s) = capVal g s` for every listed goal of
  both humans at all 8 states (48 values); `cap` is the library's `HumanModel.cap` at
  `model.toHumanModel`, `model.toWorld`, through `gac_eq_table` (`cap_eq_capTab`), the check
  `game_closed` on the 78 states of `reachableStates`, and `domQB_closeWith_onMenu`.
- **proved** `cap_s0_gA` … `cap_s0_gMid`: from `s0`, human 0: 8019/32000, 17739/32000, 1;
  human 1: 81/160, 81/100, 1. Four of the six lie strictly between 0 and 1.
- **proved** `countPower_one_h0/_h1`, `countPower_two_h0/_h1`: `X_h = Σ_g C^ζ` at all states;
  at `s0`: ζ = 1: 28879/16000 and 1853/800; ζ = 2: 701488241/512000000 and 1223929/640000.
- **proved** `countAggregate_1_1`, `_2_1`, `_1_2`: `Y = Σ_h X_h^(−a)` for (ζ, a), all states;
  at `s0` for (1, 1): 52751200/53512787.
- **proved** `countLongTerm_1_1_1`, `_2_1_1`, `_1_2_1`, `_1_1_2`: `W = E Σ_u γ^u Y^b`, γ = 9/10,
  for (ζ, a, b), all states; at `s0` for (1, 1, 1):
  503690933654091514071529/118485947308188205088000.
- **proved** `countLongTerm_bellman_s0`: `W(s0) = Y(s0) + (9/10) E W(s′)` (the instance).
- **proved** `countPower_congr`, `countAggregate_congr`, `countLongTerm_congr` (`PowerCount.lean`).
- **open** `model.WF` (laws of the model, with coverage): not attempted; the library has no
  Boolean checker for `RoundModel.WF`. The general Bellman equation of `countLongTerm`: S3BC.

## New definitions that carry meaning (for review, plan rule 37)
```lean
def countPower [Semiring K] (M : RoundModel n St Ar Ah Γ K) (C : Fin n → Γ → St → K) (ζ : ℕ)
    (h : Fin n) (s : St) : K := ((M.goals h).map fun g => C h g s ^ ζ).sum
def countAggregate [DivisionRing K] (M : RoundModel n St Ar Ah Γ K) (C : Fin n → Γ → St → K)
    (ζ a : ℕ) (who : List (Fin n)) (s : St) : K :=
  (who.map fun h => (countPower M C ζ h s ^ a)⁻¹).sum
def countLongTerm [Field K] (M : RoundModel n St Ar Ah Γ K) (πr : St → FinDist K Ar)
    (C : Fin n → Γ → St → K) (ζ a b : ℕ) (who : List (Fin n)) (γ : K) (s : St) : K :=
  (M.toRoundForm.restLaw πr M.joint s).expect fun rest =>
    discSum γ ((s :: rest).map fun s' => countAggregate M C ζ a who s' ^ b)
noncomputable def cap (h : Fin 2) (g : Gl) (s : St) : ℚ :=
  model.toHumanModel.cap model.toWorld.toEventGameForm wt (model.roundProfile πr)
    (RoundMover.human h) (fun _ _ => 0) g (.round s)
def wt := game.weight (WaitLaw.discount 0 fun _ => 9 / 10)
```
and `model : RoundModel 2 St Ar Ah Gl ℚ`, `πr`, `aim`, `unif` (module docstring of
`PowerRound.lean`: 8 states, 3 rounds, chance moves at `s0` (robot idle), `u1`, `d1`, `d2`;
goals of human 0: `{tA}`, `{tB}`, rest; of human 1: `{u2, tA}`, `{d2, tC}`, rest).

## Checks
- `leancheck Trial/Examples/PowerCount.lean: rc=0 errors=0 warnings=0 seconds=6`
- `leancheck Trial/Examples/PowerRound.lean: rc=0 errors=0 warnings=0 seconds=57`
- `lake build Trial.Examples.PowerCount Trial.Examples.PowerRound`: completed successfully.
- `#print axioms` of `cap_val`, `cap_s0_gA`, `countPower_two_h0`, `countAggregate_1_1`,
  `countLongTerm_1_1_1`, `countLongTerm_bellman_s0`: `[propext, Classical.choice, Quot.sound]`.
- Every value was also computed outside Lean in exact fractions by a direct recursion on the
  rounds (not through the event game form); the two computations agree [by hand: a script].

## Points for the user's review
1. A state inside a goal has GAC 1 (`gac`), so with (G1) every `X_h ≥ 1` and `Y` is defined at
   terminal states (there `X_h = 1`, `Y = 2`); `W` sums `Y^b` over all states of the trajectory,
   the terminal one included.
2. `W` reads the trajectories under `M.joint` (no goal conditioned on) and `πr`; the humans'
   factor (9/10, in `wt`) and the robot's `γ` are separate parameters.
3. The count-level definitions take the capability as a parameter `C`; S3BB/S3BC can use the
   tables as test cases by instantiating `C` (congruence lemmas reduce to listed goals).
4. Setting chosen without a ruling (112): exponents (ζ, a, b) ∈ {(1,1,1), (2,1,1), (1,2,1),
   (1,1,2)}; both humans counted.

## Proposed rows
- `NAMES.md` / `Trial/README.md`: count-level quantities on a Round model | `PowerCount.countPower`,
  `.countAggregate`, `.countLongTerm`, `…_congr` | exists (trial, for review);
  worked example over ℚ | `PowerRound.model`, `cap_val`, `countPower_*`, `countAggregate_*`,
  `countLongTerm_*`, `countLongTerm_bellman_s0` | exists (trial, proved).

## Next round
`model.WF` and `ProbAtDraws` (then `toGame_inRoundDomain` applies); the values over every
ordered field by `gac_mapK`; a move to `SafeAgents/Examples/` once the definitions are accepted.

# S5D progress (round 1): model codes, plan task 5.4 (extension point A)

Done (compiled, committed):
- `Trial/Mind/CodeOrder.lean` (new, no `sorry`): the hypothesis of HX-4. `isEmpty_of_refersBelow`
  (as formalised, `RefersBelow lt` with `lt` well-founded holds only if there is no code, for any
  start state), `not_refersBelow_of_start` (the natural case); the repair `RefersAfter` (states
  after at least one move; a state may hold no code); `WellNested` with its three
  characterisations; `innerBelow` along an order: existence, uniqueness, independence of the
  order; `wellNested_iff_existsUnique` (the hypothesis is also necessary, over all steps).

- `Trial/Mind/CodeFinite.lean` (new, no `sorry`): goal (a). `reachable_beliefs` (finitely many, for
  every updating rule, at most as many as the reading histories), `reachable_codes`,
  `withMind_reach_iff` (the memory is the fold of the update over the readings); the numbers
  `readingHistories_ncard_le` and `reachable_counts_ncard_le`.

- `Trial/Mind/CodeDepth.lean` (new, no `sorry`): `NestLE` (nesting depth), `rankRec_eq_of_nestLE`
  (the cut-off evaluation is exact), `nestLE_iff_cut` (the depth is sharp);
  `wellNested_iff_nestLE_refersAfter` (well-founded order = finite nesting depth of every code);
  the order by the horizon `nestLE_of_horizon`, met by `urnSpec_wellNested`; codes paired with a
  state `CodeSpec.atState`, `wellNested_atState`, met by `selfModel_wellNested_atState`;
  `selfModel_not_wellNested` (from its own start state the self-model contains itself).

- `Trial/Mind/CodeInner.lean` (new, no `sorry`): goal (b). `InnerMetric`, `innerStep` (the linear
  value of a code that reads the inner values where the moves land); `innerValue_existsUnique`,
  `innerValue_eq_innerBelow` (independent of the order), `innerValue_cut`, `innerValue_cut_exists`
  (the cut-off evaluation); `atState_eq_linValue` (a model that contains itself, read where it is
  held, has an ordinary linear value with the factor `κ + lam`; no fixed point).

- `Trial/Mind/CodeFixedPoint.lean` (new, no `sorry`): goal (c), the MARKED fixed-point construction
  for `v = b + A v` over a field: `fixedPoint_existsUnique` (total weight at most `q < 1`),
  `fixedPoint_alternative` (the weights alone decide), `fixedPoint_abs_le`, `fixedPoint_cut` (the
  cut-off evaluation misses it by at most `qⁿ R`), `fixedPointValue = (1 - A)⁻¹ b`; goal (d) for
  matrices: `fixedPointValue_eq_innerBelow`.

- `Trial/Mind/CodeFixedPointModel.lean` (new, no `sorry`): (c) and (d) for codes with a meaning.
  `LinearInnerMetric`, `innerConst` (b), `innerCoeff` (A, an expected weight), `innerStep_eq_coeff`;
  `fixedPoint_model_existsUnique` (exactly one value if the expected total weight on inner values
  is at most `q < 1`); `fixedPoint_model_eq_innerBelow` (agreement for well nested codes).

- `Trial/Mind/CodeFixedPointEx.lean` (new, no `sorry`): the guessing game on `iidWorld`, over ℚ.
  Levels: nesting depth exactly `k`, guesses `50 (2/3)ᵏ`. MARKED: `guess_fixedPoint_existsUnique`
  (instance for the discounted theorem), `self_equilibrium` (one solution), `self_noSolution`
  (`v = v + 1`), `self_everySolution` (`v = v`), `mutual_fixedPoint_iff` (4/3 and 2/3);
  `twoLevels_agree` (instance for (d)); `self_readings_differ` (the two readings of a model that
  contains itself: 2 against 1; over two steps none against 5/2).

In progress: `CodeStaged.lean` (an extension of (b): quantities with choices, such as maxima or soft
choices, that read inner values; the linear value is only one case).

Next: the report `wave12-reports/S5D-round1.md`.

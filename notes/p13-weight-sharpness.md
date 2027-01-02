# P13: sharpness of unequal-weight error bounds

**Source:** `Trial/Analyst/VersionsWeightSharpness.lean` (namespace `SafeAgents.WeightSharpness`).

**Intended targets.** Lean: `Trial/Analyst/VersionsWeightSharpness.lean`.
Note: `notes/p13-weight-sharpness.md` (new), with the short answer below suitable for
`notes/analyst.md` Section 2.  The checked source and this draft are in
`.ultramath/smyeqfmgz/m8/`; no repository file was changed.

## Answer first

A deterministic one-move form gives exact sharpness witnesses.  Reality has constant
weight $1-\varepsilon$ and the model has constant weight $1$, with the identity
interpretation map.  The form, policy, commuting proof, unit-weight proofs and weight-gap
proof are respectively `form_wf`, `policy_isPolicy`, `same_commutes`, `unitWeight` and
`weightGap`, all in namespace `SafeAgents.WeightSharpness`.

* **Linear metric.** For every ordered field and every $\varepsilon\ge0$,
  `linValue_weight_error_sharp` proves both the instance of
  `linValue_weight_error_le_met` and equality of its two sides.  The common value is
  $\varepsilon$.  The separate computation is `linValue_weight_error_eq_met`.
* **Capability.** `gac_weight_error_eq_met`, `gac_weight_error_eq_met_sum` and
  `gac_weight_error_eq_rank` compute the three right-hand sides exactly as
  $\varepsilon$ (the start has rank one).  For $0\le\varepsilon\le1$,
  `gac_weight_error_le_met_instance` directly checks all hypotheses of
  `gac_weight_error_le_met`; `unitWeight` and `weightGap` are the common data for the
  plain-sum and rank corollaries as well.
* **Natural power count, one goal.** At exponent one,
  `capCount_weight_error_eq_met_sum_one` and `capCount_weight_error_eq_rank_one` give
  equality with the respective bounds, and
  `capCount_weight_error_le_met_sum_one_instance` checks the met-sum bound instance for
  $0\le\varepsilon\le1$.  At exponent two, `capCount_weight_error_lt_rank_two` proves
  the strict inequality for every $0<\varepsilon\le1$, while
  `capCount_weight_error_le_rank_two_instance` checks that this is an instance of the
  existing bound.  Thus the natural-count linearised bound is valid but is not universally
  sharp: here the error is $1-(1-\varepsilon)^2=2\varepsilon-\varepsilon^2$, whereas
  the rank bound is $2\varepsilon$.
* **Real power count, one goal.** For real $\varepsilon\in[0,1]$ and real $\zeta\ge1$,
  `capCountR_weight_error_eq_rank` proves equality with the nonlinear rank bound, and
  `capCountR_weight_error_le_rank_instance` directly checks the instance of
  `capCountR_weight_error_le_rank`.  Both sides reduce to
  $1-(1-\varepsilon)^\zeta$.

The construction is generic over the ordered scalar field for the finite natural-exponent
results; the real-exponent result is specialised to $\mathbb R$ as required by `capCountR`.

## What is not claimed

This is a one-move, one-goal witness, not a universal sharpness theorem for arbitrary
models.  Multi-move and multi-goal calculations are outside this file's scope, a complete
equality characterisation for natural exponents greater than one is not given, and
measurable reality is not treated.  In particular, the exponent-two result is a
strictness counterexample to attainment, not a counterexample to the proved inequality.

For coordination, a separate draft by member m4,
`.ultramath/smyeqfmgz/m4/VersionsWeightSharp.lean`, was checked from a temporary copy in
this directory.  Its `SafeAgents.WeightSharp.gac_weight_error_eq` proves multi-rank
capability met-sum attainment; the present file does not depend on that proof.

## Verification

`bash scripts/check.sh Trial/Analyst/VersionsWeightSharpness.lean` and
`lake env lean -DautoImplicit=false Trial/Analyst/VersionsWeightSharpness.lean` exited 0; the
forbidden-token scan was empty. Representative axiom reports contained only `propext`,
`Classical.choice` and `Quot.sound`.

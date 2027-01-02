# P26: the global one-date reduction fails at exponent two

**Source:** `Trial/Power/Axioms/IndependentBitsOneDateGlobalCounterexample.lean`.

**Intended Lean target:** `Trial/Power/Axioms/IndependentBitsOneDateGlobalCounterexample.lean`.

## Question

Does the two-stay portion counterexample at `θ = 2` also refute the global
one-date reduction for the actual infinite-horizon `bitsLoss`, rather than only
the comparison with the two adjacent endpoint dates?

## Answer

Yes. Take `a = 1/4`, `g = 1/3`, `θ = 2`, and the feasible four-bit plan
`splitPlan = firstTwo 2 2`, which releases two bits in stay 0 and two in stay 1.
Then

```text
bitsLoss (1/4) (1/3) 2 splitPlan = 9603/39200
```

and, for **every** natural date `T`,

```text
bitsLoss (1/4) (1/3) 2 splitPlan < bitsLoss (1/4) (1/3) 2 (oneDate 4 T).
```

The first two one-date losses are exactly

```text
T = 0:  3537/11552
T = 1:  2796507/11101472.
```

For `T ≥ 2`, no infinite-sum estimate is needed. Delaying the release gives
`bitsCount (1/4) (oneDate 4 T) 0 ≤ 79/48`, by termwise comparison with the
`T = 2` history. Hence the stay-zero term alone is at least
`(79/48)^(-2) = 2304/6241`, and `9603/39200 < 2304/6241`. All other loss terms
are nonnegative. The infinite-loss evaluations use the checked prefix-plus-
geometric-tail identity, not a finite truncation.

## Checked declarations

- `isBitsPlan_splitPlan`: the split is an actual `IsBitsPlan 4` plan.
- `bitsLoss_splitPlan`: its exact infinite loss is `9603/39200`.
- `bitsLoss_oneDate_four_zero` and `bitsLoss_oneDate_four_one`: the two exact
  one-date evaluations above.
- `usedBits_oneDate_antitone` and `bitsCount_zero_le_of_usedBits_le`: the
  history-comparison argument for every `T ≥ 2`.
- `bitsLoss_splitPlan_lt_oneDate`: the strict inequality for every `T`.
- `global_oneDate_counterexample_theta_two`: feasibility plus all the strict
  inequalities.
- `not_global_oneDate_reduction_theta_two`: the direct negation of “every
  feasible four-bit plan has a no-worse one-date plan” at these parameters.

## Remaining gap

This counterexample has `θ = 2` (in the rate parameters, `η = 2ζ`), so it does
**not** refute or prove the P26 reduction in its stated range `0 ≤ θ ≤ 1`.
That range remains open. This single exact witness also does not classify every
`θ > 1`; it proves that the global reduction cannot be extended unchanged beyond
the local exponent range.

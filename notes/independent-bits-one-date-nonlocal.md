# P26: a nonlocal endpoint obstruction for independent bits

**Source:** `Trial/Power/Axioms/IndependentBitsOneDateNonlocal.lean` (namespace
`SafeAgents.TwoRates.IndependentBitsOneDateNonlocal`).

## Question

Does the adjacent-stay endpoint theorem extend verbatim to two arbitrary stays, even at the
boundary `θ = 1` (`η = ζ`)?

## Answer: no

For the actual infinite-horizon `bitsLoss`, take `a = 1/5`, `g = 1/2`, `θ = 1` and the plan
`twoDate x y` that releases `x` at stay `0` and `y` at stay `2`, with all other releases zero.
The six-bit split `(5,0,1)` is strictly better than both endpoints `(6,0,0)` and `(0,0,6)`:

```
bitsLoss (1/5) (1/2) 1 (twoDate 5 1) = 78019/90870
bitsLoss (1/5) (1/2) 1 (twoDate 6 0) = 73/85
bitsLoss (1/5) (1/2) 1 (twoDate 0 6) = 37804/43945
```

The checked theorem is `nonlocal_endpoint_counterexample`, which proves both strict
inequalities. This refutes the **nonlocal strengthening** of the adjacent-stay lemma; it does
not refute the global one-date conjecture, because it does not compare the split with one-date
plans at every other stay.

## Checked infrastructure

`ZeroAfter` and `usedBits_eq_of_zeroAfter` / `bitsCount_eq_baseline_of_zeroAfter` identify the
count after the last release with `(1-a)⁻¹`. `bitsLoss_eq_prefix_add_tail` proves, for every plan
vanishing from stay `N`,

```
bitsLoss = finite prefix + (g^N * (1-g)⁻¹) * ((1-a)⁻¹)^(-θ),
```

so the witness uses the actual infinite sum rather than a finite truncation. `isBitsPlan_twoDate`
and `zeroAfter_twoDate` supply the plan and tail hypotheses; `bitsCount_twoDate_zero` through
`bitsCount_twoDate_three` evaluate the recursion, `bitsLoss_twoDate_three` specializes the
infinite-loss formula to three stays and `θ = 1`, and `bitsLoss_twoDate_five_one`,
`bitsLoss_twoDate_six_zero`, `bitsLoss_twoDate_zero_six` give the exact rational values above.

## Scope

The global infinite-horizon reduction for arbitrary `IsBitsPlan` plans remains open. The existing
`min_twoStayLoss_endpoints_le` and `min_normalizedLossFrom_le` concern adjacent stays or abstract
normalized prefixes; this witness shows why they cannot simply be iterated across zero gaps. A
global proof needs a new nonlocal comparison or an additional hypothesis. No convergence or
path-space claim is made here.

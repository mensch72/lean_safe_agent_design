# The repeated soft rule at the boundary `β = η`

**Source:** `Trial/Power/Axioms/RoughSoftWaitBoundary.lean` (namespace
`SafeAgents.TwoRates.RoughSoftWaitBoundary`).

## Question

What is the exact scalar contraction criterion at `s = β / η = 1`, and what follows for the actual
finite-horizon mean wait in the iterated bits-first limit?

## Answer and formulas

At `s = 1` the scalar factor is `φ(1,R) = 2R/(1+R)` (`phi_one_eq`). For every real `g`, pointwise
strict contraction at every positive ratio is exactly

```
(∀ R > 0, g * φ(1,R) < R) ↔ 2g ≤ 1
```

(`strict_contraction_one_iff`), whereas a single uniform factor `ρ < 1` exists exactly when

```
(∃ ρ ∈ (0,1), ∀ R > 0, g * φ(1,R) ≤ ρ R) ↔ 2g < 1
```

(`uniform_contraction_one_iff`). Thus `g = 1/2` is the sharp equality witness: every positive ratio
contracts strictly, but no single `ρ < 1` works uniformly (`strict_contraction_one_half`,
`not_uniform_contraction_one_half`). The required ratio `2g/(1+R)` approaches `2g` as `R → 0`
without attaining it at positive `R`.

For `g = exp(-(ωr*d))`, the uniform criterion becomes `log 2 < ωr*d`
(`two_exp_neg_lt_one_iff`, `rate_boundary_uniform_contraction_iff`). Under valid natural-bit
parameters with `s = 1` and `2g < 1`, for every real `B` there are finite `b,n` with
`B < meanWait(natParams a g θ ζ 1 b, n)` (`exists_meanWait_gt_of_boundary_of_two_g_lt`); at
`β = η` and `log 2 < ωr*d`, the actual `rateParams` mean wait has the same joint unboundedness
statement (`rateParams_s_eq_one_of_eq`, `exists_meanWait_rate_gt_of_boundary_of_log_lt`). The order
is bits-first fixed-horizon convergence after a scalar `limitE` tail; `b` may depend on the chosen
horizon and on `B`. The auxiliary `exists_meanWait_gt_of_uniform_long_of_pos` weakens the old
`1 < s` hypothesis to `0 < s`.

## Scope and remaining gaps

This is not an exponential lower bound at fixed horizon; `not_eventually_exponential_lower_bound_fixed_horizon`
still applies at `s = 1`. No matching exponential lower/upper long-horizon bounds, path-space
convergence, identification of stationary continuation equations with `limitE`, or boundedness
assertion at `log 2 = ωr*d` is proved here. The absence of a uniform scalar factor at equality does
not by itself prove that the actual mean wait is bounded.

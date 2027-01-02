# Fixed-`ε₀` menu bounds: a small-error obstruction

Source: HANDOVER item 1, remaining fixed-error multi-horizon question;
`notes/weighted-metric.md` Section 7.4 and `notes/menu-least-pace.md`.

## Question

In the opposite regime

```
1 + 2β < sharpMenuConstant K (β/η) = C_K(β/η),
```
do the pointwise least sequences for a fixed `ε₀ > 0` still equal

```
leastLevelBound m K ε₀ n = (1 + 2β)^n ε₀
leastPowerBound m K ε₀ n = (1 + 2β)^n ε₀
```

for every `n`? The uniform all-error-sizes result does not answer this
fixed-error question.

## Answer

**No, throughout a nonempty small-error regime.** Assume
`0 < ζ, ξ, η, β, p₀, ω_r`, `2 ≤ K`, `1 ≤ β/η`, and the opposite-regime
inequality above. There exists `δ > 0` such that **for every**
`ε₀ ∈ (0, δ)`:

```
(1 + 2β) ε₀ < leastLevelBound m K ε₀ 1.
```

Consequently, for every such `ε₀`, the displayed level-and-power pair
equality cannot hold for all `n`: it already fails at `n = 1` through the
level component.

This is a counterexample to extending `leastInf_eq_selfPace` to the opposite
regime, not merely another uniform-pace lower bound. The witness uses
zero-duration moves, which the current `EvenMoves` and `Sound` predicates
allow.

## Proof outline

1. `sharpMenuConstant_eq_sSup_canonicalCoeffValues` writes the sharp constant
   as the supremum of finite-menu logarithmic coefficient sums. Choose a menu
   whose coefficient sum is strictly above `1 + 2β`.
2. On the affine exponential path in log-coordinates, choose each coordinate
   direction to have the sign of its menu coefficient. The derivative at zero
   is then the absolute coefficient sum (`menuPathDeriv_coeffDir`).
3. The right-hand difference quotient tends to that derivative. Hence there is
   an interval `(0, δ')` on which the absolute log tilted-mean change is
   strictly greater than `(1 + 2β) l` (`exists_threshold_logPath_abs_gt`).
   Converting natural logs to bits gives a scalar `Upto` counterexample on the
   whole interval (`exists_threshold_path_not_upto`).
4. The canonical one-step hierarchy from `RoughMenuLeastPace.lean` realizes
   every positive finite menu vector with zero-duration moves. If its scalar
   input error is `b`, put `ε₀ = b/η`. Then no valid bound pair can have
   horizon-one level value at most `g ε₀` when the scalar output violates
   `Upto (g b)` (`fixedError_obstruction_of_scalar`).
5. Here `b = l/log 2`, so `ε₀ = l/(η log 2)`. Applying
   `evenBoundsAtMost_leastInf` to the alleged least pair turns the hierarchy
   obstruction into the strict inequality for `leastLevelBound` itself.

## Lean declarations

Fresh namespace: `SafeAgents.Rough.MenuFixedErrorM7`.
Intended target path: `Trial/Rules/RoughMenuFixedError.lean`.
Imports are existing main modules only:
`Trial.Rules.RoughMenuLeastPace` and `Trial.Rules.RoughCapThreeVariational`.

Main results:

- `exists_threshold_fixedError_level_one_gt_selfPace` — the uniform threshold
  and strict horizon-one least-level gap quoted above.
- `not_leastInf_eq_selfPace_threshold_of_opposite` — for every error below
  that threshold, the all-horizon self-paced level-and-power pair equality is
  false.
- `exists_small_fixedError_level_one_gt_selfPace` — for every prescribed
  `δ > 0`, some `0 < ε₀ < δ` has the strict gap.
- `exists_fixedError_level_one_gt_selfPace` — the existential positive-error
  form.
- `not_leastInf_eq_selfPace_of_opposite` — the existential failure of the
  all-horizon pair equality.

Helper declarations:

- `coeffDir`, `logPathValues`, `coeffDir_abs`, `coeffDir_mul_coeff`,
  `logPathValues_pos`, `logPathValues_upto` — the signed logarithmic path and
  its bit-error estimate.
- `menuPathDeriv_coeffDir` — derivative equal to the absolute coefficient sum.
- `exists_threshold_logPath_abs_gt`, `exists_threshold_path_not_upto` — the
  uniform scalar interval.
- `fixedError_obstruction_of_scalar` — realization by the zero-duration
  hierarchy and exclusion of every valid pair below the proposed horizon-one
  value.

## Honest scope

- The exact least sequences are still not computed for an arbitrary prescribed
  `ε₀`, for larger errors, or at horizons `n ≥ 2`.
- The result does not address a positive-duration-only variant of the
  predicates.
- The failure is through the **level** sequence. No horizon-one power gap is
  claimed; main already proves
  `leastPowerBound m K ε₀ 1 = (1 + 2β) ε₀`
  (`RoughMenuGeneralLeast.leastPowerBound_one`).
- No numerical cap, exponent, or decimal-tightening chain is used.

## Verification

From the repository root:

```
bash scripts/check.sh Trial/Rules/RoughMenuFixedError.lean
```

exits 0 with no warnings. `#print axioms` on the five main results above
reports only `propext`, `Classical.choice`, and `Quot.sound`. The file contains
no `sorry`, `admit`, or new `axiom`.

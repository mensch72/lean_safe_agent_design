# The least uniform factor per move for menus of at most `K` actions

Source: HANDOVER item 1 (*Open, no hurry*) and `notes/weighted-metric.md`, Section 7.4
(the paragraph marked **[open]** after the `C_K(s)` table).

## Question

For `K ≥ 2`, let `C_K(s)` be the sharp scalar menu constant (`sharpMenuConstant K s`),
with `s = β/η`. Is `max (1 + 2β, C_K(β/η))` the least factor per move that works for
errors of all sizes together?

## Answer

**Yes, and it is an exact characterisation.** Under the positive metric parameters of the
equal-length model (`0 < ζ, ξ, η, β, p₀, ω_r`), for `K ≥ 2` and `1 ≤ β/η`, a pace `g`
bounds the long-term level by `g^n ε₀` for **every** edge error `ε₀ ≥ 0` (with some power
sequence) iff

```
g ≥ max (1 + 2β) (C_K(β/η)) = sharpMenuPace m K.
```

The sharp pace itself is attained, and in fact gives the same exponential bound for both
the level and the power error:

```
EvenBoundsAtMost m K ε₀
  (fun n => sharpMenuPace m K ^ n * ε₀)
  (fun n => sharpMenuPace m K ^ n * ε₀).
```

So in the opposite regime `1 + 2β < C_K(β/η)` (the case asked about in the note),
`C_K(β/η)` itself is the least uniform per-move factor over all error sizes.

## Lean declarations

Fresh namespace `SafeAgents.Rough.MenuLeastPaceM1`; import only
`Trial.Rules.RoughMenuGeneralLeast`.

* `UniformLevelPace m K g` — `∀ ε₀ ≥ 0, ∃ F, EvenBoundsAtMost m K ε₀
  (fun n => g^n * ε₀) F`.
* `sharpMenuConstant_le_of_uniformLevelPace` — any uniform pace is at least
  `sharpMenuConstant K (β/η)`.
* `one_add_two_mul_le_of_uniformLevelPace` — any uniform pace is at least `1 + 2β`.
* `evenBoundsAtMost_self_of_sharpMenuPace_le` / `sharpMenuPace_evenBoundsAtMost_self` —
  every pace at least `sharpMenuPace m K` gives the same exponential `g^n ε₀` for both
  level and power, for every `ε₀ ≥ 0`.
* `uniformLevelPace_iff_sharpMenuPace_le` — the exact iff above, in every regime.
* `uniformLevelPace_iff_leastLevelBound` — UniformLevelPace is equivalently
  `∀ ε₀ ≥ 0, ∀ n, leastLevelBound m K ε₀ n ≤ g^n ε₀`; combined with the main iff:
  `leastLevelBound_uniform_iff_sharpMenuPace_le`.
* `exists_leastLevelBound_gt_of_lt_sharpMenuPace` — every pace `g` below the sharp pace
  has an error size `ε₀ ≥ 0` and horizon `n` with
  `g^n ε₀ < leastLevelBound m K ε₀ n`.
* `sharpMenuPace_uniformLevelPace`, `not_uniformLevelPace_of_lt_sharpMenuPace` — attainment
  and failure below the sharp pace.
* `uniformLevelPace_iff_sharpMenuConstant_le_of_gt` — in the open question's regime
  `1 + 2β < C_K(β/η)`, the uniform pace is least iff it dominates `C_K(β/η)`.

The file also contains the one-step zero-duration menu realization used for the lower
bound (`hier`, `hier_ok`, `hier_sound`, `hier_even`, `hier_budget`, `hier_near`,
`vl_root`, `l_root`, and the sharp lower theorem
`sharpMenuConstant_le_of_uniformLevelPace`). That realization was developed in prior
earlier partial drafts; the copy in `Trial/Rules/RoughMenuLeastPace.lean` completes the
missing argument and the sharp-pace theorems.

## Verification

`bash scripts/check.sh Trial/Rules/RoughMenuLeastPace.lean` exits 0
(warnings only, no errors, no `sorry`/`admit`/new `axiom`). `#print axioms` on the main
theorems reports only `propext`, `Classical.choice`, `Quot.sound`.

## Honest scope

This settles the uniform factor over all error sizes, which is the **[open]** question in
`notes/weighted-metric.md`. It does **not** assert that for a fixed `ε₀ > 0` the pointwise
least sequences `leastLevelBound m K ε₀ n` / `leastPowerBound m K ε₀ n` equal
`sharpMenuPace^n ε₀`; the note's expectation that fixed-size least bounds are smaller is
consistent with this result. Zero-duration moves are allowed by the existing predicates
`EvenMoves` and `Sound`; whether a positive-duration-only variant changes the uniform
statement was not addressed.

## Suggested replacement for the note's open paragraph

**[closed]** `max(1 + 2β, C_K(β/η))` is the least factor per move that works for errors of
all sizes together (`Trial/Rules/RoughMenuLeastPace.lean`,
`uniformLevelPace_iff_sharpMenuPace_le`; attainment and both level and power with the same
exponential in `sharpMenuPace_evenBoundsAtMost_self`; opposite-regime form
`uniformLevelPace_iff_sharpMenuConstant_le_of_gt`). For a fixed error size the pointwise
least bounds are not claimed to be smaller here.

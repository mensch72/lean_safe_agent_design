# Repeated soft-rule wait: the long-stay obstruction

## Question

Under the exact five-field backward recurrence of
`Trial/Power/Axioms/RoughSoftWaitRecurrence.lean` (the model of
`tools/rates/soft_wait.py`), what happens to the finite-horizon mean wait when
`s = β/η > 1` and the stays are long?

## Answer

Write `φ_s(X) = (X + X^s)/(1 + X^s)`.  Suppose `0 < a < 1`, `0 < g < 1`,
`θ > 0`, `ζ > 0`, `s > 1`, and there is `0 < ρ < 1` with

```
g * φ_s(X) ≤ ρ * X        for every X > 0.
```

Then the mean wait is unbounded over natural bit counts `b` and finite
horizons `n`:

```
∀ B : ℝ, ∃ (b n : ℕ), B < meanWait (natParams a g θ ζ s b) n.
```

This is `exists_meanWait_gt_of_uniform_long` in
`Trial/Power/Axioms/RoughSoftWaitObstruction.lean` (namespace
`SafeAgents.TwoRates.RoughSoftWaitObstruction`).

The proof is an iterated limit.  First let the bit count `b → ∞` at a fixed
horizon `n`: the loss ratios converge to `limitR a g θ s n`
(`tendsto_state_R`) and the mean loss and mean wait converge to `limitL` and
`limitE` (`tendsto_state_L`, `tendsto_state_E`).  Under the contraction
hypothesis the limiting ratios tend geometrically to zero
(`tendsto_limitR_of_uniform_long`), so the limiting holding probabilities tend
to one (`tendsto_softHold_limitR`) and the limiting waits `limitE n` are
unbounded (`unbounded_limitE_of_uniform_long`).  For any bound `B`, a finite
horizon `n` with `B < limitE n` and convergence in `b` then give a finite bit
count `b` with `B < meanWait ... n`.

## Scope

* This is a conditional uniform long-stay statement.  It does not derive the
  existence of `ρ` from a particular inequality on the rates, and it does not
  prove the exponential scale `2^(β b/(ζ (1 + β)))`.
* Together with `notes/soft-wait-recurrence.md` (`β < η`, bounded mean wait)
  it covers both sides of the `s = 1` boundary for the recurrence.
* It does not prove convergence of the `b → ∞` limit as a path-space statement,
  nor anything about the rule within limits, release in portions, or
  least-loss plans.

## Checked declaration

Source: `Trial/Power/Axioms/RoughSoftWaitObstruction.lean`, checked with
`bash scripts/check.sh Trial/Power/Axioms/RoughSoftWaitObstruction.lean`
(exit 0) and audited by `scripts/gate.sh` with only `propext`,
`Classical.choice` and `Quot.sound`.

* `exists_meanWait_gt_of_uniform_long`: the unboundedness statement above.
* `tendsto_state_E`, `tendsto_limitR_of_uniform_long`,
  `tendsto_softHold_limitR`, `unbounded_limitE_of_uniform_long`: the pieces of
  its iterated-limit proof.

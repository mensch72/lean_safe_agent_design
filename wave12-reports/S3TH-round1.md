# S3TH, round 1: step G5 on the rule of a state (random waits)

Branch `wave12-a`. Files (new, both `Trial/`, 0 `sorry`): `Trial/Power/CountRand.lean` (441
lines), `Trial/Power/CountRandSplit.lean` (130 lines). Nothing moved to `SafeAgents/`: every
result names the new definitions, which are meanings for review.

## Reading
As G3 in `CountDuration.lean`: on the rule of a state. A random wait is a `Multiset (ℝ × ℝ)` of
pairs `(p, d)` (`IsWait`: `p, d ≥ 0`, `Σ p = 1`); the sure wait `d` is `(1, d) ::ₘ 0`.

## Meanings for review (full text in `Trial/Power/CountRand.lean`, docstrings there)
- `waitMean f D := (D.map fun p => p.1 * f p.2).sum`, `IsWait`, `coinWait` (0 or 2, ½ each).
- `eventRule a ζ D m := waitMean (fun d => dtRule a ζ d m) D` (chance event, then sure waits).
- `capRule a ζ D m := (1 − (E a^D)^ζ)/(1 − a^ζ) + (E a^D)^ζ Σ q^ζ x` (capability kernel).
- `capMeanRule`: kernel of `capRule`, immediate term `(1 − E a^(ζD))/(1 − a^ζ)` (ruling 112).
- `AxiomG5Sure R a ζ := ∀ d ≥ 0, ∀ m, PairsIn (Ici 0) m → R ((1,d) ::ₘ 0) m = dtRule a ζ d m`.
- `AxiomG5Chance R := ∀ D, IsWait D → ∀ m, PairsIn (Ici 0) m →
  R D m = waitMean (fun d => R ((1,d) ::ₘ 0) m) D`.
- `AxiomG5Cap R a := ∀ D D', IsWait D → IsWait D' → waitMean (a^·) D = waitMean (a^·) D' →
  ∀ m, PairsIn (Ici 0) m → R D m = R D' m`.
- `waitAdd D₁ D₂` (independent sum) and `AxiomG5Split R := ∀ D₁ D₂ waits, ∀ m,
  R (waitAdd D₁ D₂) m = R D₁ ((1, R D₂ m) ::ₘ 0)` (`CountRandSplit.lean`).

## Items
- proved `eventRule_eq`: on waits, `eventRule = (1 − E a^(ζD))/(1 − a^ζ) + E a^(ζD) Σ q^ζ x`.
- proved `eventRule_sure`, `eventRule_chance`; proved `eventRule_of_axioms`: Sure ∧ Chance ⇒
  `R = eventRule` on waits (characterisation, any `a`, `ζ`).
- proved `capRule_sure` (`a > 0`), `capRule_cap`; proved `capRule_of_axioms` (`0 < a < 1`):
  Sure ∧ Cap ⇒ `R = capRule` on waits. So under (Cap) the immediate term, open in the note, is
  forced: `(1 − (E a^D)^ζ)/(1 − a^ζ)`, that of the sure wait `d*` with `a^(d*) = E a^D`.
- proved `eventRule_eq_capRule_one`: at `ζ = 1` the two rules agree on waits.
- proved `half_rpow_ne`, `coinWait_kernel_ne`, `eventRule_ne_capRule`: for `0 < a ≠ 1`,
  `0 < ζ ≠ 1` the rules differ at the coin wait (strict Jensen).
- proved `g5_exponent_one`: Sure ∧ Chance ∧ Cap (`0 < a < 1`, `ζ > 0`) ⇒ `ζ = 1`.
- proved `capMeanRule_sure`; disproved (Cap) for the variant: `not_capMeanRule_cap`.
- proved `waitMean_waitAdd`, `waitMean_waitAdd_mul`, `isWait_waitAdd`, `eventRule_split`
  (`a > 0`), `capRule_split` (`0 < a < 1`): both rules meet the split of a random wait, so
  axiom (a) of G3 does not separate the kernels; (Chance) and (Cap) do.
- open: several robots. On the rule `q` is an input, so every result above holds verbatim with
  `q` read under the profile of all AI players; the definition of that `q` on models (joint
  profile, SemiMarkov) is not written. Open: whether `capMeanRule` meets (Chance) (by hand:
  no, at one successor of count 1 for `ζ ≠ 1`); the Jensen direction in general `D`; (R0).

## Checks
    leancheck Trial/Power/CountRand.lean: rc=0 errors=0 warnings=0
    leancheck Trial/Power/CountRandSplit.lean: rc=0 errors=0 warnings=0
    lake build Trial.Power.CountRand, Trial.Power.CountRandSplit: completed successfully
    eventRule_of_axioms, capRule_of_axioms, g5_exponent_one, not_capMeanRule_cap,
    eventRule_split, capRule_split: [propext, Classical.choice, Quot.sound]

## To merge
Import lines for `Trial.lean`: `import Trial.Power.CountRand`,
`import Trial.Power.CountRandSplit`. `Trial/README.md` rows: the two files, "G5 on the rule:
two kernels of a random wait, axioms, characterisations; all proved; definitions for review".
`NAMES.md` (when reviewed): `waitMean`, `IsWait`, `eventRule`, `capRule`, `capMeanRule`,
`AxiomG5Sure`, `AxiomG5Chance`, `AxiomG5Cap`, `AxiomG5Split`, `waitAdd`, `coinWait`.

## Proposed status paragraph for the note, Section 5.5 (not edited by me)
"Proved on the rule (wave 12, `Trial/Power/CountRand.lean`, `CountRandSplit.lean`): with the
compatibility `AxiomG5Sure` (sure waits give D-t), (Chance) `AxiomG5Chance` characterises the
event rule (`eventRule_of_axioms`; kernel `E a^(ζD) q^ζ`, immediate term
`(1 − E a^(ζD))/(1 − a^ζ)`), and (Cap) `AxiomG5Cap` characterises the capability rule with the
immediate term `(1 − (E a^D)^ζ)/(1 − a^ζ)` (`capRule_of_axioms`, `0 < a < 1`). Both meet the
split of a random wait; together they force `ζ = 1` (`g5_exponent_one`). Models with random
waits and the `q` of several robots are not built."

## Points for the user's review
1. (Chance) and (Cap) stand side by side (ruling 109); they are incompatible for `ζ ≠ 1`.
   Which is the reading of a random wait is a modelling decision; B4 has the same shape.
2. (Cap) is stated through `E a^D` with the discount `a` of the capability; a variant through
   `E a^(ζD)` would make it equivalent to the event rule's dependence. Not stated.

## Next round
G6: weights on actions, the splitting axiom with the volumes of ruling 64, the exponent of the
weight (`CountAct*.lean`); if wanted first, `q` of several robots on a model.

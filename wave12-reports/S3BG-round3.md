# S3BG, round 3: the worked example with a robot policy that solves equation (5) (Checkpoint 3)
New files `Trial/Examples/PowerPolicyModel.lean` (model, policy, laws) and
`Trial/Examples/PowerPolicy.lean` (values). Changed: `PowerRoundWF.lean` (one new theorem),
`PowerRoundPaper.lean` (docstring only). No `sorry`; no library file changed.
For `Trial.lean`: `import Trial.Examples.PowerPolicyModel`, `import Trial.Examples.PowerPolicy`.
## Why
Two weaknesses of the example of rounds 1 and 2, found when its reports were checked:
1. Eleven results (`paper_eq7`, …) are stated at ζ = 1; the paper assumes ζ > 1
   (`notes/normalisation.md`, Section 1). They are true, but outside its range; their docstrings
   now say so.
2. The robot's action never changes the law of the next state under `π⁰_H`, so equation (5) gives
   the even mixture for a trivial reason.
The new model is `PowerRound.model` with another transition kernel, and nothing else changed;
ζ = 2, ξ = η = ρ = β_r = 1, γ_h = γ_r = 1/2, all in the paper's range.
## Items (namespace `SafeAgents.PowerPolicy`)
- **proved** `policy_solves` (`PowerPolicy.lean`): at every state that is not terminal and for both
  actions, the probability that `πr` gives is the power-law weight (5), where `L` and the
  capabilities inside it are those under `πr` itself. `πr(s0)(L) = 13979061926496/28400091019913`,
  `πr(u1)(L) = 14/27`, 1/2 at `d1`, `u2`, `d2`.
- **proved** `countAction_all`: `2^(−Q_r)` for `L`, `R`: `s0`: 14421029093417/4673882593332 and
  41032/13719; `u1`: 91/34 and 49/17; equal at `d1`, `u2`, `d2`.
- **proved** `cap_val` (the 48 capabilities of the listed goals, equation (1)), `countPower_h0`,
  `countPower_h1` (2), `countAggregate_all` (3), `countLongTerm_all` (4), `bellman_eq7` (7), each at
  all eight states.
- **proved** `model_wf`, `πr_isPolicy`, `model_inRoundDomain` (`PowerPolicyModel.lean`).
- **proved** `PowerRound.model_inRoundDomain` (`PowerRoundWF.lean`), for the first example.
- **correction** of round 2: its report said that Round-domain membership still needs
  `ProbAtDraws`. It does not: `RoundModel.toGame_inRoundDomain` needs only `model.WF`.
- **[by hand]**, not stated in Lean: the backward recursion has no other solution on the menus (the
  policy at a state reads `L` at later states only).
## New definitions that carry meaning (for review, plan rule 37)
`PowerPolicy.model` (the kernel) and `PowerPolicy.πr` (the table); no new notion. The kernel:
```lean
      | .s0, .L, [.U, _] => ⟨[(.u1, 1)]⟩
      | .s0, .L, [.D, _] => ⟨[(.d1, 1)]⟩
      | .s0, .R, [_, _] => ⟨[(.d1, 1)]⟩
      | .u1, .L, [_, .U] => ⟨[(.u2, 1)]⟩
      | .u1, .L, [_, .D] => ⟨[(.u2, 1 / 2), (.d2, 1 / 2)]⟩
      | .u1, .R, [_, _] => ⟨[(.d2, 1)]⟩
      | .d1, _, [_, .U] => ⟨[(.u2, 1)]⟩
      | .d1, _, [_, .D] => ⟨[(.d2, 1)]⟩
```
(round 3 as before, with 1/2 and 1/2 from `d2`).
## Checks
- `leancheck`: the four files `PowerPolicyModel`, `PowerPolicy`, `PowerRoundWF`, `PowerRoundPaper`:
  rc=0 errors=0 warnings=0 (6, 60, 6 and 10 seconds); all four modules built, no warning.
- `#print axioms` of `model_wf`, `model_inRoundDomain` (both), `cap_val`, `countLongTerm_all`,
  `countAction_all`, `policy_solves`, `bellman_eq7`: `[propext, Classical.choice, Quot.sound]`.
- Outside Lean: a solver in exact fractions, written from the equations in the notes and not from
  the Lean files, gave the tables; it also gives the Lean values of `PowerRound.lean`
  (`C(s0)` of four goals, `W(s0)` for ζ = 1 and ζ = 2, `2^(−Q_r(s0, L))`).
- All values rest on kernel evaluation (`decide +kernel`); `cap_eq_capTab` and the laws do not.
## What the criterion of Checkpoint 3 still lacks; points for the user
- The five count-level definitions are still trial definitions (review; bridging to S3BB, S3BC).
- Not covered: level T as a value per trajectory; the trajectory count `V_h`; ρ ≠ 1; β_r ≠ 1.
- Why every number is rational: ζ, ξ, η, ρ and β_r are natural numbers and γ_h, γ_r are rational;
  then (1) to (5) use only field operations. Only the logarithms I, P, L, Q_r leave ℚ.
- The parameters were chosen without a ruling. Proposed rows: `PowerPolicy.policy_solves`,
  `.bellman_eq7`, `.countAction_all`, `.model_inRoundDomain` | proved (trial).

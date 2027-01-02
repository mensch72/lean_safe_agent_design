# P05: information-policy values and non-separating bounds

**Sources:** `Trial/Levels/BracketInfoGaps.lean` (namespace `SafeAgents.HiddenInfo`) and
`Trial/Levels/BracketPath.lean` (namespace `SafeAgents`).

## Question 1: must information-policy γ/μ agree with the state-wise values without separation?

**Answer: no.** The five-state `HiddenInfo` model of `Trial/Levels/BracketInfo.lean` has a chance
root, two hidden decision states and constant information for the deciding mover. Every legal
information policy has root value `1/2`, while the state-wise values are different:

```
γ_state = 0 < 1/2 = min Γ_info,
μ_state(nobody, player) = 1 > 1/2 = min M_info,
μ_state(player, nobody) = 0 < 1/2 = min M_info.
```

Thus restricting both sides of the minimax game to information policies can lower the cap in one
orientation and raise it in the other; there is no universal equality or order in the
non-separating case. This does not refute the one-sided bounds already proved in
`Trial/Levels/BracketInfo.lean`. The names are `not_infoSeparates_player`,
`infoGamma_gap_root`, `isLeast_infoGammaValues_root`,
`isLeast_infoMuCaps_nobody_player_root`, `isLeast_infoMuCaps_player_nobody_root` and
`infoMuCaps_gap_directions`.

## Question 2: what is a fixed information policy's value under the model's own reading?

**Answer: it is exactly the lifted state policy's core linear value.** For arbitrary `G`, `w`,
`σ`, contributions `cm`, factors `κ`, boundary `bd`, group `grp` and information policy `τ`,
writing `σ̃ = σ.updateGroup grp (G.liftInfo grp τ)`,

```
infoValue(G,σ,bd,grp,τ,ownRead(w,cm,κ)) = linValue(G,w,σ̃,cm,κ,bd).
```

The underlying no-optimiser identity is
`optValue(G,σ,bd,false,false,ownRead(w,cm,κ)) = linValue(G,w,σ,cm,κ,bd)` (`optValue_fixed_eq_linValue`,
`infoValue_eq_linValue`), requiring only `Semiring K` and `LinearOrder K`. For a terminal indicator
`bad`, unit weights, zero contributions and unit factors, the value is the path-law probability
of reaching `bad` under the lifted policy (`linValue_terminal_eq_pathLaw`,
`infoValue_terminal_eq_pathLaw`), under `Field K`, `LinearOrder K`, `IsStrictOrderedRing K`,
`WaitWF D`, `G.WF` and legality of the lifted policy.

## Scope and what remains open

These are fixed-policy identities at a start state. They do not identify an information-policy
optimum with a responsibility-tree optimum, nor prove a conditional-value identity at an internal
tree node, nor a macro-count aggregation theorem. The next concrete proofs are the root and
internal-node responsibility-tree identities with their `NoAbsentMindedness`, `Marks` and
`HistRes` hypotheses, macro-count aggregation and spliced-model consistency; the partial-overlap
design remains open, and `InfoSeparates` remains only a sufficient condition for equality.

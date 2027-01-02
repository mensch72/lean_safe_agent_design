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

## Beyond separation: the condition that enters the proof

`Trial/Levels/BracketInfoBeyond.lean` replaces `InfoSeparates` by the condition actually used:
a state policy that attains the state-wise optimum reads the group's joint information
(`ReadsInfo`). For the guaranteed likelihood, `isLeast_coarseGamma_infoValues_iff` says that the
state-wise value is the least information-policy value exactly if some legal information policy
attains it; `isLeast_coarseGamma_infoValues_of_readsInfo` and
`isLeast_coarseGamma_infoValues_of_optimal_readsInfo` give the sufficient condition. The predicate
`AllReadInfo` says every state policy reads a group's information; `InfoSeparates.allReadInfo`
shows separation implies it, and groups without events satisfy it without separation.

For the minimax cap, `isLeast_coarseMu_infoGroupMuCaps_of_readsInfo` says hiding the minimising
group does not raise the cap if an optimal minimising state policy reads its information;
`isLeast_coarseMu_infoOthersMuCaps_of_allReadInfo` says hiding the maximisers does not lower the
cap if all their state policies read their information; and
`isLeast_coarseMu_infoCaps_of_readsInfo_allReadInfo` combines them. The separation corollaries are
`isLeast_coarseMu_infoOthersMuCaps_of_infoSeparates`,
`isLeast_coarseMu_infoGroupMuCaps_of_infoSeparates` and
`isLeast_coarseMu_infoCaps_of_readsInfo_infoSeparatesOthers`. These remain sufficient conditions;
the non-separating example above shows no universal equality follows without them.


## Root tree-view identities for the guaranteed likelihood

`Trial/Levels/BracketTreeRoot.lean` connects the fixed-policy `linValue` of the closed profile
`closeProfileOpen` with the responsibility tree likelihood: for a well-formed `G`, policy `π`,
pure opened-mover profile `κ` and label-based ambiguity resolution `kA`, the fixed-policy root
identity is `Resp.linValue_terminal_eq_like_treeView_closeProfile`. With
`O = Resp.closeProfileOpen S opened`, the state-wise guaranteed likelihood computed with
`G.ownRead 1 0 1` is a lower bound for every such tree likelihood
(`Resp.coarseGamma_le_like_treeView_closeProfile`), requiring neither `OneSource`, `TreeShaped` nor
a recall hypothesis. If additionally `G.TreeShaped x₀` and `G.AmbiguityObservesState` hold, every
tree resolution is represented by some `kA` for a fixed-profile core value
(`Resp.exists_linValue_closeProfile_eq_like_treeView_of_treeShaped`) and the state-wise guarantee
is at most root `Responsibility.gamma`
(`Resp.coarseGamma_le_gamma_treeView_root`).

The reverse inequality `Responsibility.gamma ≤ G.coarseGamma`, and hence equality of the two
optimum notions, is not proved: it needs an optimal state policy representable by a pure
label-based tree profile (possible extra hypotheses such as `OneSource` and
`CompleteInformationAtDraws` were not carried through). No internal-node conditional-value
identity, information-policy minimax `μ` identity, macro-count theorem or spliced/partial-overlap
result is claimed here; the tree-shapedness and ambiguity-observation hypotheses are essential to
the representative step.

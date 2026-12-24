# S4D, round 2: reordering hidden sub-moves within an event (task 4.4, first time-boxed round)

Branch `wave12-a`. One file, `Trial/Models/Reorder.lean` (imports `SafeAgents.Models.Waypoints`
only), no `sorry`. The smallest case is proved; the general claim is **not yet stated in Lean**
(the round was cut short). `Responsibility/` was not opened; nothing is claimed for it.

## Items
- stated (definitions, for review): `SwapData` (two event types `e₁`, `e₂`, middle states
  `mid₁`, `mid₂ : S.A → X`, the common landing law `L : S.A → S.A → FinDist K X`, the common
  flag `last` of the second sub-move); the relation `EventGameForm.IsSwapAt G G' σ σ' w w' z d`.
- proved: `EventGameForm.IsSwapAt.nextWaypointAt_eq`: under the relation, the rank laws and
  policies on the menus, `G.nextWaypointAt w σ z = G'.nextWaypointAt w' σ' z` (the kernel of the
  waypoint chain at the state where the pair starts). If the second sub-move is hidden too
  (`d.last = false`), the hypothesis `hcont` asks that the kernels agree at the states charged
  by `d.L`; with `d.last = true` (the pair ends the event) it is vacuous.
- proved (helpers, candidates for `Core/Dist` later): `FinDist.smul_expect`,
  `FinDist.expect_comm` (exchange of two expectations over a commutative semiring).
- open: the profile-level correspondence as a lemma (policies `G.lift π`, `G'.lift π'` satisfy
  `pol₁`, `pol₂` when the information states agree); the general claim (an event with any number
  of hidden sub-moves, any permutation; all states of the waypoint chain); the linear metrics.
- fixed from the merge checks: the header of `Trial/Resp/Recall.lean` now points to
  `RecallCheck.lean` for the Boolean check and the toy.

## The relation (fields of `IsSwapAt`; `d : SwapData S X K`, `[CommSemiring K]`, same `S`, `X`)
```lean
pre    : G.pre z = FinDist.pure (d.e₁, z)
land₁  : ∀ a₁, G.land d.e₁ z a₁ = FinDist.pure (d.mid₁ a₁)
wp₁    : G.wp d.e₁ z = false
pre₂   : ∀ a₁, G.pre (d.mid₁ a₁) = FinDist.pure (d.e₂, d.mid₁ a₁)
land₂  : ∀ a₁ a₂, G.land d.e₂ (d.mid₁ a₁) a₂ = d.L a₁ a₂
wp₂    : ∀ a₁, G.wp d.e₂ (d.mid₁ a₁) = d.last
pre', land₁', wp₁', pre₂', land₂', wp₂' : the same for G' with e₂ first (through d.mid₂)
pol₁   : ∀ a₂, σ' d.e₁ (d.mid₂ a₂) = σ d.e₁ z      -- explicit correspondence of policies
pol₂   : ∀ a₁, σ d.e₂ (d.mid₁ a₁) = σ' d.e₂ z
weight : ∀ a₁ a₂ x', w ⟨z, d.e₁, z, a₁, d.mid₁ a₁⟩ * w ⟨d.mid₁ a₁, d.e₂, d.mid₁ a₁, a₂, x'⟩
           = w' ⟨z, d.e₂, z, a₂, d.mid₂ a₂⟩ * w' ⟨d.mid₂ a₂, d.e₁, d.mid₂ a₂, a₁, x'⟩
```
Both sides of the theorem are the composed kernel of the pair,
`∑ a₁ a₂ x', σ₁(a₁) σ₂(a₂) L(a₁, a₂; x') (w₁ w₂) (last ? δ_{x'} : N(x'))`.

## Checks
- `leancheck Trial/Models/Reorder.lean: rc=0 errors=0 warnings=1` (deprecated name, replaced);
  `lake build Trial.Models.Reorder Trial.Resp.RecallCheck` succeeded with no warning.
- `#print axioms IsSwapAt.nextWaypointAt_eq`: `[propext, Classical.choice, Quot.sound]`.

## To merge
- `Trial.lean`: `import Trial.Models.Reorder`. `Trial/README.md`: `Models/Reorder.lean`: swap of
  two adjacent sub-moves as a relation; invariance of the kernel of the waypoint chain there.

## Points for the user's review
1. Both models live on the same state type; each uses its own middle states. The clauses hold
   for all actions (on or off the menu), which is stronger than needed.
2. The middle step is deterministic (`FinDist.pure`): chance between the two sub-moves is not
   covered. The first sub-move is hidden in both orders; the waypoint flag stays on the second.
3. Weights: only the product over the pair must agree (e.g. discounting by the total duration).
4. The policy correspondence is a hypothesis on state policies, not derived from profiles yet.

## Second time-boxed round would do [a sketch, nothing compiled]
1. `IsSwapAt.of_profiles`: from `G.info (owner e₁) z = G'.info (owner e₁) (mid₂ a₂)` and the
   mirror equality, `pol₁`, `pol₂` hold for `σ = G.lift π`, `σ' = G'.lift π`.
2. A congruence step (same one-step law and flags at `x`, kernels equal at the landing states
   ⟹ equal at `x`), then by induction on the rank: if on a set `W` of common states every state
   is a "same step" or a swap with landing states in `W`, the kernels agree on `W`. General
   reorderings are then the reflexive-transitive closure of such steps (ruling 107).
3. Linear metrics: they read the model only through the kernel of the waypoint chain and the
   per-event weights; state this dependence and conclude, or report where it fails.

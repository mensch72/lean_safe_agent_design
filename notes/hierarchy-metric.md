# The candidate metric on a hierarchy of models, in Lean (trial, for review)

Written 24 December 2026 (wave 12). Source: the public note "A candidate power metric for a
hierarchy of models" (21 December 2026), called "the note" below. This file says how the trial
files `Trial/Power/Compound*.lean` render the note's objects, what is proved about them, and what
is not yet defined. Nothing here is adopted (ruling 109): the count is a candidate, and the
note's axioms (H1) to (H4) and (GR) are to stand beside it as predicates. Tags: **[Lean]** proved
in Lean with the standard axioms, **[by hand]**, **[open]**.

## 1. The definitions (for review, plan rule 37)

All in `Trial/Power/Compound.lean`, except the reading of a Round model, which is in
`Trial/Power/CompoundSingle.lean` and described in Section 2.

* **A model, as far as the metric reads it**: `WayModel K D H A Ar X`. The terminal states;
  the weights `Ψ` (`stateW`) and `Ψ_h` (`actW`; not acting is `none`, with the weight 1); the
  waypoints `(a, x′)` of each human (`ways`); the law of the duration of a move that ends at the
  waypoint aimed at (`aimLaw`); the law of duration and landing under `π⁰_H` (`moveLaw`, and
  `moveLawOf` given the robot's action); a rank.
* **`Ψ_h(y) = Ψ_h(a) Ψ(x′)`**: `WayModel.wayW`.
* **`q_h(y ∣ x)`**: `WayModel.aimQ disc`, the expectation of the discount `disc` of the duration
  under `aimLaw`. The discount is a parameter of the metric, not a part of the model (the ruling
  of 3 December 2026).
* **`(Ψ_h(y)/p₀)^(1−ζ) q^ζ`**: `WayModel.wayTerm term p₀ disc`. The term is a parameter:
  `termReal ζ w q = w^(1−ζ) q^ζ` over ℝ, `termNat n w q = w (q/w)^n` over a field (the exact
  layer).
* **`V_h` on one model**: `WayModel.count`, the core's `linSolve` with the constant `V̄_h` at
  the terminal states and 1 elsewhere; `WayModel.RankLaw` says that moves lower the rank.
* **The hierarchy**: `Hierarchy K D H A Ar ι St`. A model per node `i : ι`; `root`, `parent`
  (the root is its own parent), `depth`; `enter i x` names the child that refines the stretch
  starting at `x`, with its entry law; `exit c e` is the exit law `ε_c(· ∣ e)`; `humans` is
  `ω_h`; a rank on the situations. `Hierarchy.IsTree` holds the laws of the tree.
* **A situation**: `Sit ι St`, the list of the states on the chain, finest first;
  `Hierarchy.IsSit` picks the chains from the root.
* **A hand-over**: `Hierarchy.hand`, one step: at an exit the chain is shortened and the
  parent's state is drawn anew (`exitStep`), at the start of a refined stretch it is extended
  (`enterStep`); `none` at a settled situation.
* **`R(s′ ∣ s, x′)`**: `Hierarchy.settle`, hand-overs repeated until the situation is settled,
  by the core's `rankFix`; for a move from `⟨i, x⟩ :: up` that lands at `x′`, `R` is
  `settle (⟨i, x′⟩ :: up)`.
* **The edge**: `Hierarchy.atEdge`, the settled situations whose finest state is terminal.
* **`V_h` on situations**: `Hierarchy.count`, `linSolve` on all situations. A situation that is
  not settled has the constant 0 and the hand-over as its kernel (no goal is added, no factor);
  the edge has `V̄_h`; every other settled situation has 1 and the moves of the finest model.
  `HandLaw` and `WayLaw` say that hand-overs and moves lower the rank.
* **A hierarchy of one model**: `Hierarchy.single`, with the edge data `Hierarchy.singleBar`.

**Readings that depart from the letter of the note, or add to it.**

1. *The landing is part of the waypoint of the compound model.* The note's equation sums over
   the landings `x′` of the finest model and then over the settled situations `s′`; two exits
   that lead to the same state of the parent are two waypoints. `Hierarchy.count` follows the
   equation, so a waypoint of the compound model is `(a, x′, s′)`, not `(a, s′)`.
2. *Hand-overs are steps of the linear system.* The count is defined on every situation, settled
   or not; at a situation that is not settled it is the expectation under the hand-over. The
   note's equation with `R` is then a theorem (`count_handover`), not the definition.
3. *The rank of the compound model is a datum.* `Hierarchy.rank` with the laws `HandLaw` and
   `WayLaw` witnesses that the compound model is acyclic, as `rank` does for a Round form. A
   rank derived from the ranks of the models (lexicographic along the chain) is [open].
4. *One type of actions and one set of player labels for all models.* A player absent from a
   model has waypoints with the action `none` there.
5. *The edge data are a function of the situation* (`Vbar : H → Sit ι St → K`), read at the edge
   only.

## 2. What is proved [Lean]

`Trial/Power/CompoundRec.lean`, for every field `K` and every term:

* `countKern_rankDecreasing`: under `HandLaw` and `WayLaw` the kernel of the count lowers the
  rank; so the count is the unique solution of its linear system (`count_eq`, `count_unique`).
* `count_hand`, `count_edge`, `count_move`: the equations at the three kinds of situations.
* `settle_none`, `settle_some`: the law `R` is well defined under `HandLaw`.
* `count_settle`: the count at any situation is its expectation under `R`.
* `count_handover`: the note's equation,
  `V_h(s) = 1 + ∑_y term(Ψ_h(y)/p₀, q_h(y ∣ x)) ∑_s′ R(s′ ∣ s, x′) V_h(s′)`.

`Trial/Power/CompoundSplit.lean`, over ℝ:

* `splitTerm_prop`: if a hand-over splits a waypoint into parts whose volumes and probabilities
  are both in proportion to `R`, its term is `term(w, q) ∑ R V`: the identity
  `(Ψ R/p₀)^(1−ζ) (q R)^ζ = (Ψ/p₀)^(1−ζ) q^ζ R` behind the note's equation.
* `handoverNeutral_iff`: for `ζ > 1`, among the splits `S` of the volume with positive parts
  that add up to the volume, the hand-over is neutral (`HandoverNeutral`: outcomes with equal
  counts leave the term unchanged) exactly for `S = R`. Any other split makes the hand-over
  create power (`one_lt_split_sum`); none destroys it (`one_le_split_sum`, Jensen). Without the
  hypothesis that the parts add up there are other solutions, so it is part of the statement.

`Trial/Power/CompoundSingle.lean`:

* `WayModel.count_unique`, `Hierarchy.single_count`: a hierarchy of one model has the count of
  that model.
* `RoundModel.wayModel` (a definition, for review): the reading of a model of the Round domain.
  The waypoints of a human are the successors of the state with the action `none`, so the weight
  of a waypoint is the mass of the landing; every round has the duration 1; the move ends at the
  successor aimed at with the aim probability `aimProb`; `π⁰_H` is the joint law of the model.
* `RoundModel.single_count_eq_n2Weight`: for a Round model with the laws of the form, the count
  of the hierarchy of its reading, with `termReal ζ`, a discount with `disc 1 = a` and the
  continuation count 1, is the weighted count N2-w, `n2WeightCount a ζ p₀`
  (`SafeAgents/Power/Axioms/CountWeighted.lean`), for every real `ζ` and `p₀`.

## 3. Not yet defined or proved

* The levels over ℝ: `I_h = (1/ζ) ld V_h`, `P`, `V_L` (a second linear system on the
  situations, from `moveLaw`), `L`, `Q_r`.
* (H1) to (H4) and (GR) as predicates on an abstract count of hierarchies, with the relation
  "a model is added to the tree" (ruling 107), and their verdicts for `Hierarchy.count`. None
  is derived here yet [open]. Expected: (H2) as a cut theorem (the count inside a leaf model is
  the count of that model with the exit values handed down) [a sketch]; (H3) from the
  inequality that the note sketches.
* That hand-overs and moves keep `IsSit`; that `R` is a probability on settled situations when
  the entry and exit laws are; the variant (C) of the note.

## 4. Points for the user's review

The readings 1 to 5 of Section 1, the reading `RoundModel.wayModel` of a Round model, and:
whether the discount should stay a parameter with the durations in the model (as here), or the
model should carry discounted probabilities; whether `ways` should list the waypoints (as here,
so a waypoint of probability 0 is still a goal for `ζ = 0`) or be the support of a law.

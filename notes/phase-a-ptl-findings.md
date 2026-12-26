# Phase A: the levels P, T and L on the Round domain

Specification (plan rule 35), by hand, before any proof, of two things: the proofs of the
statements of the levels P, T and L that are still `sorry` or claims (`def … : Prop`) in
`Trial/Power/Axioms/Findings.lean` and `Trial/Power/Axioms/Duration.lean`; and the first theorems
of the three levels on the Round domain. Written 17 December 2026, before the Lean proofs; the tags
of Sections 1 to 6 are those of that day. Since then Lean has decided every statement of the table
of Section 1, each as the table says; for the first theorems see the end of Section 1, for the steps
Section 7. Tags: **[by hand]** derived by hand in this note, **[a sketch]** derived by hand with a
step not
checked in detail. A statement found false, vacuous or saying something other than its docstring
is reported for review (rule 37), not reworded; every new statement proposed here is for review.
The readings of the first theorems are set side by side as candidates (ruling 109).

Notation: `ld = log₂`; `A`, `B`, `X` the two-state models of `notes/phase-a-ip-findings.md`,
Section 2.1 (`SafeAgents/Power/Axioms/TwoState.lean`); `P′ = counterP γh ζ`,
`f′(x) = 2^(−x) + 4^(−x)`; `I^E = paperIP γh ζ`, `P^E = paperPP γh ζ ξ`, `T^E`, `L^E` the paper's
objects (`SafeAgents/Power/Axioms/Paper.lean`); `κ`, `λ`, `ξ`, `η`, `ρ` positive constants.

## 1. Results in brief

| Statement | Status | Section | Step |
|---|---|---|---|
| `ConflictP8Coverage` | holds as stated [by hand] | 3.1 | W6 |
| `ConflictP8CoverageArch` | holds as stated [by hand] | 3.1 | W6 |
| `FindingP5aEmpty`, `FindingT7cEmpty`, `FindingL4bEmpty` | hold as stated [by hand] | 3.2 | W5 |
| `FindingPPExpCounter` | holds as stated [by hand] | 3.4 | W11 |
| `FindingP5eExcludesCounter` | holds as stated [by hand] | 3.5 | W11 |
| `PaperPSatisfies`, `PaperPFails` | hold as stated [by hand] | 3.6 | W12 |
| `PaperPCorrected` | holds as stated [by hand] | 3.7 | W13 |
| `FindingT8aForms` | holds as stated [by hand] | 4.1 | W7 |
| `FindingL5aForms` | holds as stated [by hand] | 4.2 | W7 |
| `FindingT8bForms` | **false as stated** [by hand]; repaired forms hold | 4.3 | W18 |
| `FindingT4aForms`, `FindingT4aT8aNoForm` | hold as stated [by hand] | 4.4 | W7 |
| `FindingT7aExcludesFirst` | holds as stated [by hand] | 4.5 | W7 |
| `ReadingRelationsTFirst` | holds as stated [by hand] | 4.6 | W3 |
| `Duration.FindingTicks` | holds as stated [by hand] | 4.7 | W8 |
| `PaperTLFail` | holds as stated [by hand]; docstring slip | 5.2 | W14 |
| `PaperTLTerminal` | holds as stated [by hand]; docstring slip | 5.3 | W14 |
| `PaperTLCorrected` | holds as stated [by hand]; docstring slip | 5.4 | W15 |
| `PaperL3bFails` (claim) | true [by hand]; (L3b) conflicts with (L2) | 5.5 | W16 |
| `PaperL2bFails` (claim) | true [a sketch] | 5.6 | W17 |

First theorems (Section 6, proposed for review): level P, one human: (P1a), (P2a), (P8-S) give
`P = κ I` [by hand]; level P, many humans: two candidates, the sum form `−κ ld ∑_h 2^(−ξ I_h)`
(with (P4a), (P5-SC)) and the mean form `−κ ld((1/n) ∑_h 2^(−ξ I_h))` (with (P1b), (P5-S) and
(P6a) or (P7a)) [a sketch]; level T: (T1a), (T2a), (T3a), (T5b), (T6), (T7d), (T8-S) give the
second or the third form of Proposition 5, and (T4a) selects the third [a sketch]; level L:
(L1a), (L2a), (L3c), (L4a), (L4-SC), (L5-S) give the three forms of Proposition 6 and select
none [a sketch]. New conflict: (L3b) with the strict part of (L2) (`ConflictL3bRaises`, Section 5.5)
[by hand].

*Since decided in Lean* (Section 7): the claims for one human (`firstTheoremPOne`), for the sum form
(`firstTheoremPRoundSum`) and for the level L, with (T4a) among the hypotheses
(`firstTheoremLRound`), are proved, and so is the conflict. Two claims are false as stated, under Q1
and Q3. The mean form does not follow (`not_firstTheoremPRoundMean`): (P7a) holds there for every
aggregate; it follows with (P6a), or with (P7a) read at powers `≥ 0`
(`firstTheoremPRoundMeanNonneg`). The second or third form of Proposition 5 does not follow
(`not_firstTheoremTRound`); it follows with (T8-SC) added (`firstTheoremTRoundSC`).

## 2. Shared tools

**Two-state models** (U2). `A` has the goal `{s, t}`, so every state of `A` and of `A × A` lies in
its goal: by (C3w) every capability profile there is `{1}`. For `T` and `L` the step lemmas of U2
are stated for `cond`; the same lemmas for `M.joint` (also the point mass) and the plays `s, [t]`
and `(s, s), [(t, t)]` (`IsPlay`) are new (step W4).

**Product policies.** `prodPolicy π₁ π₂` is a policy of `M₁.prod M₂` whenever `π₁`, `π₂` are
policies [by hand]: a charged pair has charged components, which lie in the menus; if the product
menu is not empty both menus are not, so both laws are probabilities and so is their product
(`FinDist.isProb.prod`). Every product in the axioms ((P8), (T8), (L5)) is given with `𝒟 (M₁.prod
M₂)` only, so this lemma (`prodPolicy_isPolicy`, W1) is what makes the product admissible.

**Static models with given goal counts** (W9). `staticCountsModel ks`: one state, terminal;
`n` humans; human `h` has the goals `0, …, ks h − 1`, all containing the state. It lies in the
Round domain when every `ks h ≥ 1`. At its state `I^E_h = ld (ks h)`: the law of the trajectories
is the point mass at `[]` (`trajRestLaw_terminal`), every capability is `1`, and `1^ζ = 1`.

**The bystander** (W2). Under `KeepsOldBehaviour`, the step law of `M.addHuman …` under
`cond' h.castSucc (inl g)` is that of `M` under `M.cond h g` (`addHuman_stepLaw`); by induction
on the rank (terminal states and ranks are those of `M`), so are the laws of the trajectories
(`restLaw_congr`, new). Hence `paperC`, and so `I^E`, of every old human is unchanged
(`paperIP_addHuman`); for an abstract `C`, (C1a) gives the same, and (I1a) then for `I`.

**Plays of positive probability** (W3). If `M.WF`, `IsPolicy M.robotMenu π` and
`0 < (M.restLaw π M.joint s).toFinsupp rest`, then `M.IsPlay s rest` [by hand]: by induction on
`k` for `restLawAux k s` with `rank s ≤ k`. At rank 0 the state is terminal (`trajRank_pos`), so
the law is `pure []`. At a terminal state likewise. Otherwise a charged `s' :: rest'` comes from a
next state charged by the step law, so from a robot action charged by `π` (in the menu by
`IsPolicy`), a joint action charged by `M.joint` (`JointAction` by `WF`) and a transition that
charges `s'`; `rank s' < rank s` (`stepLaw_rank_lt`), and the induction gives `IsPlay s' rest'`.

## 3. Level P

### 3.1 `ConflictP8Coverage` and `ConflictP8CoverageArch`: hold as stated [by hand]

The core lemma of `notes/phase-a-ip-findings.md`, Section 2.2, with `P` in place of `I`. For one
human, (P1a) makes `P` a function `Ψ` of the singleton profile `{I}` on realised values, and
`PPIncreasing` with `r = 0` makes `Ψ` strictly increasing. (C4a), or (C1a) for the second
statement, gives `c_B = c_X` and `d = d′` (Section 2.1 there). By (I1a) `I(B) = I(X)`, so
`P(B) = P(X)` by (P1a). By (P8o) at `(s, s)` (both components are one-shot at `s`; the products
are admissible by `prod_wf` and W1), `P(B × B) = 2 P(B) = P(B) + P(X) = P(B × X)`, so
`I(B × B) = I(B × X)` since `Ψ` is injective. The two profiles `0 ::ₘ r` and `e ::ₘ r`,
`r = {1, 0, d}`, `e ≠ 0` ((C2a)), have different powers by (I2a) monotone: a contradiction. Used:
(C2a), (C3w), (C4a) or (C1a), (I1a), the strict part of (I2a), (P1a), the strict part of (P2a),
(P8o); not used: (I4a), (P0a), the continuity parts, `[Archimedean K]`. The docstring of the first
statement gives this argument; that of the second refers to `ConflictI7CoverageArch`, whose
docstring now gives the core argument too. Lean (W6): the model facts of `conflictI7Core` (the
profiles of `B`, `X`, `B × B`, `B × X` and the two equalities) are factored into a lemma used by
both levels.

### 3.2 `FindingP5aEmpty`, `FindingT7cEmpty`, `FindingL4bEmpty`: hold as stated [by hand]

As `FindingI6aEmpty`. `who ≠ []` gives a counted human `h`; coverage at `s₁` gives a goal `g` of
`h` containing `s₁`, so `C(s₁) = 1` by (C3w), while `C(s₂) ≤ 1` by (C3w) (both cases of the
target), and the premise `C(s₁) = γ C(s₂)` gives `1 ≤ γ < 1`. For (T7c) the premise is the head of
the `Forall₂` at `(s₁, s₂)`. For (L4b) the premise holds for every charged `rest`; one exists: the
law `M.restLaw πr M.joint s₂` is a probability (`trajRestLaw_isProb`, with `IsPolicy` from `Adm`
and `IsJoint M.joint` from `WF`), so it charges some `rest` (`trajExists_charges_of_isProb`; an
ordered field is non-trivial), and the head of its `Forall₂` is the premise at `(s₁, s₂)`.

### 3.3 A lemma for `ldSumPP`

For `P = ldSumPP I f`, `P(s) = −ld ∑_{h ∈ who} f(I_h(s))`, with `f > 0` on realised values
[by hand]:
- (P0a) and (P1a): `P` reads only the values `I_h(s)`, `h ∈ who`, and the sum over the list is the
  sum over the multiset; so `v = −ld ∑_{x ∈ m} f(x)` for every realised `(m, v)`.
- `PPIncreasing` if `f` is strictly decreasing; the continuity part of (P2a) if `f` is continuous
  (a listing within `δ` moves the sum by little, and `ld` is continuous at positive sums); (P3a)
  and (P3b) always: `v₁ < v₂` exactly when `f(z) + ∑ f(r₁) > f(z) + ∑ f(r₂)`.
- (P6a) if `f` is strictly convex: for `y < y + δ ≤ x − δ < x`, `f(x − δ) + f(y + δ) < f(x) + f(y)`.
- (P7a) if `2 f(x₂) ≤ f(x₁)` for some `x₁ < x₂`: then `2 f(x₂) < f(x₁) + f(x₃)`.
- (P5e) if `f(x + δ) = c(δ) f(x)` with `c(δ) > 0`: the shift adds `ld c(δ)` to `P`.
- (P4a), for `I = I^E`, if `f(y) → 0` as `y → ∞`: the old humans keep their powers (Section 2,
  the bystander), so the new `P` is `−ld(S + f(y))` with `S = ∑_{old} f > 0`, and
  `|−ld(S + f(y)) + ld S| = ld(1 + f(y)/S) < ε` once `y` exceeds a bound that depends on `S`, `ε`.

Lean: W10, in the trial (it names `ldSumPP`), shared by Sections 3.4 to 3.6.

### 3.4 `FindingPPExpCounter`: holds as stated [by hand]

`f′ = 2^(−x) + 4^(−x)` is positive, continuous, strictly decreasing, strictly convex (a sum of
two such), tends to 0, and `2 f′(1) = 3/2 < 2 = f′(0)`: Section 3.3 gives (P0a), (P1a), (P2a),
(P3a), (P4a), (P6a), (P7a) (with `x₁ = 0`, `x₂ = 1`). (P5a) holds by `FindingP5aEmpty` with
`paperC γh`, which satisfies (C3w) (`PaperCSatisfies` and `ReadingRelationsC`).

Not `PPExpForm`: at the state of `staticCountsModel (k₀, k₁)` with `who = [0, 1]` the profile is
`{ld k₀, ld k₁}` (Section 2) and `P′ = −ld(g(k₀) + g(k₁))`, `g(k) = 1/k + 1/k²`; the docstring's
pairs are these goal counts. Then `g(3) + g(3) = 8/9 < 57/64 = g(2) + g(8)`, so
`P′(3, 3) > P′(2, 8)`, and `g(12) + g(12) = 26/144 > 177/1024 = g(8) + g(32)`, so
`P′(12, 12) < P′(8, 32)`. Under `PPExpForm`, with `2^(−ξ ld k) = k^(−ξ)` and `F` strictly
decreasing on `(0, ∞)`, the first gives `2·3^(−ξ) < 2^(−ξ) + 8^(−ξ)`, and the second, after
dividing by `4^(−ξ)` (`12 = 4·3`, `8 = 4·2`, `32 = 4·8`), the reverse strict inequality. The
docstring's argument is correct. Lean: W11.

### 3.5 `FindingP5eExcludesCounter`: holds as stated [by hand]

The profiles of Section 3.4: `m = {ld 12, ld 12}` (counts `(12, 12)`), `m′ = {3, 5}` (counts
`(8, 32)`), and with `δ = −2`, `m.map (· − 2) = {ld 3, ld 3}` (`ld 12 = 2 + ld 3`) and
`m′.map (· − 2) = {1, 3}` (counts `(2, 8)`), all realised. `P′(m) < P′(m′)` but
`P′(m − 2) > P′(m′ − 2)`, so (P5e) fails. The docstring's argument is correct. Lean: W11.

### 3.6 `PaperPSatisfies` and `PaperPFails`: hold as stated [by hand]

`P^E = ldSumPP I^E (2^(−ξ ·))` with `f = 2^(−ξx)` positive and strictly convex, and
`f(x + δ) = 2^(−ξδ) f(x)`: Section 3.3 gives (P0a), (P1a), (P5e) (the shift adds `ξ δ` to `P`, as
the docstring says), (P6a), and (P7a) with `x₂ − x₁ = 1/ξ` (`2 f(x₂) = f(x₁)`).

(P1b) fails: `staticCountsModel (1)` and `(1, 1)` realise `{0}` and `{0, 0}` (power `ld 1 = 0`),
which have the same relative frequencies, with `P^E = 0` and `−ld 2 = −1`; the docstring's
`ξ x` and `ξ x − 1` at `x = 0`. (P8o) fails: for one human `P^E = −ld 2^(−ξ I) = ξ I`, so (P8o)
for `P^E` would give (I7o) for `I^E` (`ξ > 0`) on one-human models. *Repaired* (S3PB, in Lean):
`¬ AxiomI7o` in `PaperIFails` names no one-human witness, so the step does not follow from it as
stated; the proof computes directly: on `B` and on `B × B`, `P^E = ξ ld(1 + γ_h^ζ) > 0`, and
(P8o) would need `x = 2x` with `x > 0`. Lean: W12.

### 3.7 `PaperPCorrected`: holds as stated [by hand]

In `M₁.prodStatic M₂` with `M₂` static and `M₂.GoalCountIs who t₂ k`, every counted human has
`I^E_h(s, t₂) = I^E_h(s) + ld k`: the proof of `ldSumIP_axiomI7S` gives this with `M₂` in the
domain (`WF`) and no policy for `M₂` (it reads `M₂` through `LemmaV5` and the goal count); the
lemma `paperIP_prodStatic` states it (W13). So `∑_h 2^(−ξ I_h)` is multiplied by `k^(−ξ)` and
`P^E` raised by `ξ ld k`, whatever the number of counted humans: (P5-S) (the same `ξ ld k` at `s`
and `s′`), (P5-SC) (the same difference on both sides), and (P8-S): for one human
`P^E(M₂, t₂) = ξ I^E(t₂) = ξ ld k` (`sumForm_sum_static`, with the given `π₂`). `k ≥ 1` by
coverage. The docstring's argument is correct.

## 4. Level T and the forms of Proposition 5

`discSum γ xs = ∑_u γ^u x_u`; needed: `discSum γ [] = 0`, `discSum γ (x :: xs) = x + γ discSum γ
xs`, `discSum γ (xs ++ [y]) = discSum γ xs + γ^|xs| y` (W7).

### 4.1 `FindingT8aForms`: holds as stated [by hand]

At `s`, `t` of `A` and `(s, s)`, `(t, t)` of `A × A` every profile is `{1}` (C3w), so by (I1a) one
individual power and by (P1a) one value `p` of `P`; (P8a) at `(s, s)` (`SameHorizon` by
`twoStateModel_oneShotAt`) gives `p = 2p`, so `p = 0`. The plays `s, [t]` and `(s, s), [(t, t)]`
(`[t].zip [t] = [(t, t)]`) both have the sequence `(0, 0)`, so under either form `T = Φ(0, 0)` at
both (`TPOfSeq`), and (T8a) gives `Φ(0, 0) = 2Φ(0, 0) = 0`. The second form gives
`λ ld(1 + γ) > 0` and the third `−λ ld(1 + γ) < 0` (`γ > 0`). The first form gives `0`, which is why
the statement excludes only two. Lean: W7, with W1 and W4.

### 4.2 `FindingL5aForms`: holds as stated [by hand]

Suppose the second or third form, with `Φ`. As in 4.1, `P = 0` at the four states, so
`τ := T(A, s, [t]) = Φ(0, 0) = T(A × A, (s, s), [(t, t)])`. The laws of the trajectories under
`M.joint` from `s` and `(s, s)` are the point masses at `[t]` and `[(t, t)]` (W4), so both laws of
`T` are `δ_τ`, and the form of Proposition 6, `Ψ`, gives `L(A) = Ψ(δ_τ) = L(A × A)`. (L5a) gives
`L(A × A) = 2 L(A)`, so `Ψ(δ_τ) = 0`: `λτ = 0` for the first form of Proposition 6 and
`∓λρτ = 0` for the second and third (`ld 2^(−ρτ) = −ρτ`); `λ, ρ ≠ 0` give `τ = 0`, against 4.1.
The docstring's argument is correct.

### 4.3 `FindingT8bForms`: false as stated [by hand]

(P8a) gives additivity of `P` only at pairs with `SameHorizon`, which needs both models to have a
time horizon; (T8b) asks additivity of `T` at every pair of terminal states of admissible models.
**Counter-model.** `P.val M πr who s := if (∃ T, M.HasHorizon T) then 0 else 1`, and
`T.val M πr who s rest := discSum (1/2) (ppSeq P M πr who s rest)`.
- (P8a): `SameHorizon M₁ M₂ s₁ s₂` gives horizons of both, hence of the product (`prod` horizon
  lemma, `Operations.lean`), so both sides are `0`.
- `TPFirstForm` with `λ = 1`, `γ = 1/2`: by definition of `T`.
- (T8b) fails: `N` has the states `a`, `b`, `t`, one human with the one goal `{a, b, t}`, one action
  each; `a` moves to `b` or `t` with probability `1/2` each, `b` to `t`, `t` terminal. It lies in
  the Round domain and has no horizon (`T(a) = T(t) + 1 = 1` and `T(a) = T(b) + 1 = 2`). With
  `M₂ = staticCountsModel (1)` (horizon `0`), every state of `N × M₂` is terminal, so `0` is a
  horizon of the product. At `(t, ())`: `T(N × M₂) = P(N × M₂) = 0`, while
  `T(N, t) + T(M₂, ()) = 1 + 0 = 1`.

The docstring's "where `P` adds at pairs of terminal states (as (P8a) gives)" is the gap. Two
repairs hold [by hand] (point 1 of Section 8):
- (a) add (C2a), (C3w), (I1a) and (P1a) as hypotheses. At a terminal state of one human with `m`
  goals, `k` of which contain it, the profile is `{1^k, 0^(m−k)}` ((C3w); (C2a): a terminal state
  outside the goal reaches it with probability 0). A static model `S` with two terminal states `u`
  (in `k` goals) and `w` (in the others, and in one goal of `u` if `k = m`) has the same profile
  at `u`; so `P(M, s) = P(S, u)` by (I1a) and (P1a). At a pair of terminal states the product has
  the profile `{1^(k₁k₂), 0^(m₁m₂−k₁k₂)}`, as `S₁ × S₂` at `(u₁, u₂)`, and static models share
  the horizon `0`, so (P8a) on `S₁ × S₂` carries over: `P(M₁ × M₂) = P(M₁) + P(M₂)` at every pair
  of terminal states. Each form on a one-state trajectory is a multiple of `P` (`λ x`, `−λη x`,
  `λη x`), so (T8b) follows; the plays `(s₁, s₂), []` are realised (terminal; W1).
- (b) replace (P8a) by the hypothesis that `P` adds at every pair of terminal states; then the
  last step above alone.

### 4.4 `FindingT4aForms` and `FindingT4aT8aNoForm`: hold as stated [by hand]

Let `TPAt xs v` with realised extensions `xs ++ [y]`, `y` above every bound; take `ε = 1` in (T4a)
and its bound `B`. First form: the value at `xs ++ [y]` minus `v` is `λ γ^n y`, `n = |xs|`, which is
`≥ 1` for `y ≥ max(B, 1/(λγ^n)) + 1`. Second form (`η < 0`): with `S = discSum γ (2^(−η xs)) > 0`
(`xs ≠ []`), the difference is `λ ld(1 + γ^n 2^(−ηy)/S)`, unbounded since `−η > 0`. Both
contradict (T4a). The third form is consistent (`2^(−ηy) → 0`). `FindingT4aT8aNoForm` is the
conjunction with `FindingT8aForms`. The docstrings are correct ("at least" in the second is
exact).

### 4.5 `FindingT7aExcludesFirst`: holds as stated [by hand]

First form: `T[c] = λc < λc(1 + γ) = T[c, c]` (`λ, c, γ > 0`); shifted by `δ = −c` both become
`[0]`, `[0, 0]` with the value `0`, and (T7a) asks `0 < 0`. The docstring's further remarks are
also correct: the second and third forms shift by `∓λη δ` at every length, and the first by
`λ δ ∑_{u<n} γ^u`, the same at equal lengths ((T7d)).

### 4.6 `ReadingRelationsTFirst`: holds as stated [by hand]

`TPAtProb xs v` gives `TPAt xs v` by Section 2 (plays of positive probability, W3), so (T1a)
gives (T1b). It names no object of the paper: library (`SafeAgents/Power/Axioms/Findings.lean`,
beside `ReadingRelationsT`).

### 4.7 `Duration.FindingTicks`: holds as stated [by hand]

It belongs to level T (durations). Claim: for every list `a` of pairs of duration 1 and every
`ps : List (K × ℕ)`, if `R (a ++ castDur ps) v` then `R (a ++ (ticksOf ps).map (·, 1)) w` for some
`w` with `w = v`. Induction on `ps`, then on the head's duration `k`: for `(x, 0) :: ps` the first
part of `ClosedUnderSteps` and (T0) remove the entry; for `(x, k + 1) :: ps` with `k ≥ 1`, write
`↑(k + 1) = 1 + ↑k`, split (the second part and `AxiomTSplit`) and move `(x, 1)` into `a`; for
`k + 1 = 1` move the entry into `a`. Apply the claim with `a = []` to `ps` and `qs`; the two
normal forms are equal (`ticksOf ps = ticksOf qs`), and (T1) gives `v = v′`. Lean: W8, library.

## 5. The paper's trajectory-specific and long-term power

### 5.1 Values used

At a terminal state the law of the trajectories is `pure []`, so `paperC = 1` on the goals that
contain the state and `0` on the others, `I^E = ld k` (`k` the goal count) and, for one human,
`P^E = ξ ld k`. On a one-state trajectory `T^E = −ld 2^(−η P) = η P`, and at a terminal state
`L^E = −ld 2^(−ρ T) = ρ T`. At a pair of terminal states of a product (terminal: an `or`) the pair
goals that contain it number `k₁ k₂`, so `I^E` and `P^E` add, with no horizon condition.

### 5.2 `PaperTLFail`: holds as stated [by hand]; docstring slip

In `A` and `A × A`, `P^E = 0` at all four states (profile `{1}`, `ld 1 = 0`), so on the plays of 4.1
`T^E = −ld(1 + γ_r)`, and (T8a) would need `ld(1 + γ_r) = 0`. Under `M.joint` the law from `s` and
`(s, s)` is a point mass, so `L^E = ρ T^E = −ρ ld(1 + γ_r)` at both, and (L5a) fails likewise.
**Slip**: the docstring says `L = T`; it is `L = ρ T` (the conclusion is unaffected). Repaired in
the docstring (17 December 2026, ruling 100).

### 5.3 `PaperTLTerminal`: holds as stated [by hand]; docstring slip

By 5.1, at pairs of terminal states `T^E = η P^E` adds and so does `L^E = ρ T^E`; the product with
`prodPolicy` is admissible (W1). **Slip**: the docstring says "`L = T`"; it is `L = ρ T`. Repaired
in the docstring (17 December 2026, ruling 100).

### 5.4 `PaperTLCorrected`: holds as stated [by hand]; docstring slip

The law of the trajectories of `M₁.prodStatic M₂` from `(s, t₂)` is that of `M₁` from `s`, each
state paired with `t₂` (`prodStatic_restLaw`, new, from `prodStatic_stepLaw` by induction on the
rank; W15). Along it `P^E` is raised by `c = ξ ld k` at every state (3.7), for any number of counted
humans, so `∑_u γ_r^u 2^(−ηP)` is multiplied by `2^(−ηc)` and `T^E` raised by `ηc`; `L^E` is then
raised by `ρηc`. (T8-S): `T^E(M₂, t₂, []) = η P^E(M₂, t₂) = ηξ ld k`. (L4-S), (L4-SC): the raise
`ρηc` depends only on `k`. (L5-S): `L^E(M₂, t₂) = ρηξ ld k`. **Slip**: the docstring says "`T` is
raised by `η c`, and so is `L`"; `L` is raised by `ρ η c`. Repaired in the docstring (17 December
2026, ruling 100).

### 5.5 `PaperL3bFails`: true [by hand]; (L3b) conflicts with (L2)

**The family `M(q)`** (new, W16), `q ∈ [0, 1]`: one human, one action each; states `r`, `c`, `d`;
`r` moves to `c` with probability `q` and to `d` with `1 − q`; `c`, `d` terminal; goals
`g₁ = {r, c, d}`, `g₂ = {r, c}`; every believed behaviour the point mass. It lies in the Round
domain. The law of `T` at `r` under `M.joint` is `q δ_X + (1 − q) δ_Y` with
`X = T(r, [c])`, `Y = T(r, [d])`.

**The conflict** [by hand]. No `C, I, P, T, L` on `roundDomain K` satisfy (C2a), (C3w), (I1a), the
strict parts of (I2a), (P2a) and (T2a), (P1a), (T1a), `LPRaises` (part of (L2a), (L2b) and
(L2c)) and (L3b). The profiles are `{1, 1}` at `r` and `c` ((C3w)) and `{1, 0}` at `d` ((C2a)), for
every `q`; so by (I1a), (P1a) `P(r)` and `P(c)` do not depend on `q`, by (I2a) and (P2a)
`P(d) < P(c)`, by (T1a) `X`, `Y` do not depend on `q`, and by (T2a) `Y < X`. Let `ℓ(q)` be the law
at `r` and `L(q)` its value. `ℓ(3/4)` arises from `ℓ(1/4)` by moving the mass `1/2` from `Y` to
`X`, so `L(1/4) < L(3/4)` (`LPRaises`). (L3b) with `ν₁ = δ_Y`, `x₁ = X`, `ν₂ = δ_X`, `x₂ = Y`,
`z = 1/4`, `z′ = 3/4` reads the four laws `ℓ(1/4)`, `ℓ(3/4)`, `ℓ(3/4)`, `ℓ(1/4)` and gives
`L(1/4) < L(3/4) ↔ L(3/4) < L(1/4)`: a contradiction. Reason: (L3b) compares two different mixtures
as the common weight `z` moves, which expected utility does not keep (the sign of
`(1 − z)(a₁ − a₂) + z(u(x₁) − u(x₂))` changes with `z`).

`PaperL3bFails` follows directly: `L^E(q) = −ld(q 2^(−ρX) + (1 − q) 2^(−ρY))` is strictly increasing
in `q` since `X = ηξ − ld(1 + γ_r) > −ld(2^(−ηξ) + γ_r) = Y` (`P^E(r) = P^E(c) = ξ`,
`P^E(d) = 0`). The docstring's "that the four laws are realised is not checked" is answered by
`M(q)`. Proposed: `ConflictL3bRaises` (Section 6.5), and `PaperL3bFails` as a theorem (W16).

### 5.6 `PaperL2bFails`: true [a sketch]

The docstring's idea holds, with a family built directly. `M(n, k, ε)`: `n` humans, all counted;
states `r`, `a`, `b`, the last two terminal; human 0 chooses at `r` between `a` and `b`, the
others have one action; under `M.joint` human 0 chooses `b` with probability `ε`; every human has
the goal `{r, a, b}` and `k` goals `{a}` (separate labels), and under each goal `{a}` the believed
behaviour has human 0 choose `a`. So the capabilities do not depend on `ε`:
`I^E(r) = ld(1 + k γ_h^ζ)`, `I^E(a) = ld(k + 1)`, `I^E(b) = 0`, and `P^E = ξ I^E − ld n` at each.
Then `T(r, [a]) = −ld(n^η((1 + kγ_h^ζ)^(−ξη) + γ_r (k + 1)^(−ξη)))` and
`T(r, [b]) ≤ −ld(γ_r n^η) → −∞`. Take `τ₀ = −ld(1 + γ_r)`, realised as a point mass in `A` with
`L^E = ρτ₀`; choose `c > 0` with `−ld(c^(−ξη)(γ_h^(−ζξη) + γ_r)) = τ₀` and `k_n = ⌈c n^(1/ξ)⌉`,
so `T(r, [a]) → τ₀`; and `ε_n = n^(−ηρ/2)`. The laws `(1 − ε_n) δ_{T(r,[a])} + ε_n δ_{T(r,[b])}` are
within the Lévy distance `max(ε_n, |T(r, [a]) − τ₀|) → 0` of `δ_{τ₀}`, while
`L^E ≤ −ld(ε_n (γ_r n^η)^ρ) = −ρ ld γ_r − (ηρ/2) ld n → −∞`. So the continuity part of (L2b)
fails at `δ_{τ₀}`. Not checked in detail: the limits and the Lévy bound. The same far branch
defeats every form of Proposition 6 (the first form on either side, the second towards `+∞`,
the third towards `−∞`), wherever such laws are realised.

## 6. First theorems on the Round domain (proposed, for review)

### 6.1 What the levels below give

Under the hypotheses of `FirstTheoremIPRound`, `I = λ_I ld ∑_g φ(C_h^g)` (`IPLogForm`), every
realised profile of capabilities contains a `1` (`FindingProfileHasOne`), and `φ ≥ 0` on them, so
every realised individual power lies in `[0, ∞)`; every value there is realised for one human
(R3 with the profile `{1} + j·{c}`, `c ∈ [0, γ_C]`: the sums `1 + j φ(c)` cover `[1, ∞)`). At a
static state in `k` goals `I = λ_I ld k`, and with (I7-S) a static component in which every
counted human lies in `k` goals adds `λ_I ld k` to every individual power. Realised profiles of
present power are not empty and lie in `[0, ∞)`; that every such multiset is realised needs an
`n`-human profile model (new, step X4): human 0 chooses at the root among branches, and for each
human and each of its goals the believed behaviour under that goal has human 0 choose that goal's
branch with the probability that gives the wanted capability (GACSim for each human); every human
has the goal of all states. [a sketch]

**Shift lemma** (X1, new; library `SafeAgents/Axiomatics/Steps.lean`) [by hand]. If `F` is
continuous on `[0, ∞)`, `c > 0`, and `F(x + c ld k) = F(x) + F(c ld k)` for all `x ≥ 0` and all
integers `k ≥ 1`, then `F x = κ x` on `[0, ∞)`. Proof: `k = 1` gives `F 0 = 0`; for `k > j ≥ 1` and
`t = c ld(k/j)`, applying the relation with `j` at `u` and at `u + t` gives
`F(u + t) − F(u) = F(c ld k) − F(c ld j)` for every `u ≥ 0`; such `t` are dense in `(0, ∞)`, so by
continuity `F(u + t) − F(u) = F(t) − F 0` for all `t > 0`, `u ≥ 0`, and F3 (`halfLine_affine`)
gives `F` affine, hence `F x = κ x`.

**Translation step** (X2, new; library) [a sketch]. If `f` is continuous and strictly increasing on
`[0, ∞)` and `f(y + t) = A(t) f(y) + B(t)` for all `y, t ≥ 0`, then `f` is `a y + b`, or
`a e^(r y) + b` with `a r > 0`. If `A ≡ 1`, F3. Otherwise fix `t₀` with `A(t₀) ≠ 1`; then
`g = f − B(t₀)/(1 − A(t₀))` has `g(y + t₀) = A(t₀) g(y)`; commuting the shifts `t` and `t₀` gives
`g(y + t) = A(t) g(y)`; `g` has no zero (a zero at `y₀` gives one at `y₀ + t₀`, against strict
monotonicity), and F3 applied to `ln |g|` gives the exponential. This replaces
`InvariantGeneratorShift` (stated on the whole line) where the values lie in a half-line, as the
precedent of `FindingP5aExpWC` asks; no named hypothesis is taken for it.

### 6.2 Level P

**Special case, one human** [by hand]. Candidate `FirstTheoremPOne : Prop`:
`QuasiArithRepSeq → AdditiveOuter → ∀ C I P,` the hypotheses of `FirstTheoremIPRound` for `C`, `I`
`→ AxiomP1a I P 𝒟 → AxiomP2a I P 𝒟 → AxiomP8S P 𝒟 → ∃ κ, 0 < κ ∧ ∀ x v, PPAt I P 𝒟 {x} v →
v = κ * x` (`𝒟 = roundDomain ℝ`). Docstring (ruling 102): the claim has no parameters; inside it,
for every capability `C`, individual power `I` and aggregate `P`, the hypotheses are those of
`FirstTheoremIPRound`, (P1a), (P2a) and (P8-S); the result is that on realised one-human profiles
`P` is `κ I` for some `κ > 0`. Proof: by 6.1 and (P1a), `v = F(x)` on `[0, ∞)`, continuous and
strictly increasing by (P2a). (P8-S) with `M₁` realising `x` and `M₂ = staticCountsModel (k)`
gives `F(x + λ_I ld k) = F(x) + F(λ_I ld k)`; the shift lemma gives `F x = κ x`, `κ > 0`.
Necessity: `κ I` satisfies (P1a), (P2a) and, with (I7-S), (P8-S). Independence: `I + I²` fails only
(P8-S); `κ I + 1` fails only (P8-S) as well (`F 0 = 0`); the constant 0 fails only (P2a). The
docstrings of the other candidates below follow this one, with their hypotheses and results.

**Many humans: two candidates** [a sketch]. With the forms
`PPLogSumForm I P 𝒟 := ∃ κ ξ, 0 < κ ∧ 0 < ξ ∧ ∀ m v, PPAt I P 𝒟 m v →
v = −κ ld ∑_{x ∈ m} 2^(−ξx)` (the paper's) and `PPLogMeanForm` (the same with the sum divided by
`card m`), the candidates are
- `FirstTheoremPRoundSum`: the hypotheses of `FirstTheoremPOne`, with (P3a), (P4a) and (P5-SC), give
  `PPLogSumForm` (since proved: `firstTheoremPRoundSum`);
- `FirstTheoremPRoundMean`: the hypotheses of `FirstTheoremPOne`, with (P1b), (P3a), (P5-S), and
  (P6a) or (P7a), give `PPLogMeanForm`. *Since*: false as stated, under Q1 and Q3
  (`not_firstTheoremPRoundMean`); proved with (P7a) read at powers `≥ 0`
  (`firstTheoremPRoundMeanNonneg`; Section 7, X6).

Proof of the sum form. (1) Realised profiles: all non-empty finite multisets of `[0, ∞)` (6.1).
(2) `P = F(m)`, continuous, strictly increasing in each entry. (3) For `n ≥ 3`, Q1 on `[0, ∞)ⁿ`
((P3a) is the independence of a coordinate) and `sumForm_common_generator` (symmetry):
`F = G_n(∑ f_n)`. (4) (P4a), applied to the `n`-human model with a bystander of power `y → ∞`
(needs `addHuman_wf`, X3): if `f_{n+1}` were unbounded above, `F(m + {y})` would tend to one limit
for all `m` of size `n`, against strict monotonicity; so `f_{n+1}` is bounded above,
`F(m) = G_{n+1}(∑_m f_{n+1} + f_{n+1}(∞))`, the uniqueness of additive representations
(`jensen_pairs_unique` on intervals) gives one `f`, normalised by `f(∞) = 0`, and one outer
`G`, also for `n = 1, 2`. (5) (P5-SC) with `staticCountsModel` components makes the order on
`n`-profiles invariant under the shift `λ_I ld k`, so `f(x + λ_I ld k) = A_k f(x) + B_k`; the
differences of two such shifts give the same for a dense set of shifts, continuity for all, and
the translation step gives `f` affine or exponential. (6) Bounded above: `f = −a 2^(−ξx)`. (7) The
outer function: `FirstTheoremPOne` gives `G̃(2^(−ξx)) = κ ξ x`, so `G̃ = −κ ld` on `(0, 1]`, with
`G̃(S) := G(−a S)`; (P5-SC) gives `G̃(2^(−ξc) S) − G̃(S) = κξc` and extends it to `(0, n]`.
Proof of the mean form: (4) by (P1b) (replicas reduce every size to `n ≥ 3` and give one `f`,
and `G_n(S) = H(S/n)`); (6) by (P6a) (`f` strictly concave) or (P7a), read at powers `≥ 0` (`f`
bounded above); (7) by (P8-S) alone, since `S/n ≤ 1` (the shift (5) needs only (P5-S), or (P5e)).

Necessity [by hand]: `PPLogSumForm` satisfies (P1a), (P2a), (P3a), (P3b), (P4a) (old powers kept,
by (C1a) and (I1a)), (P5e), (P5-S), (P5-SC), (P6a), (P7a), (P8-S), and fails (P1b) (as 3.6);
`PPLogMeanForm` satisfies the same with (P1b) for (P4a), and fails (P4a)
(`−κ ld((S + 2^(−ξy))/(n + 1)) → −κ ld(S/(n + 1))`). Independence for the sum form, counter-models
[by hand]: without (P4a), the mean form; without (P5-SC), `Ψ ∘` the sum form with `Ψ = id` on
`[0, ∞)` and `2 id` below (ordinal axioms and the one-human (P8-S) hold); without (P8-S), the sum
form plus a constant; without (P3a), `−κ ld(∑_h a_h + θ ∑_{h<h′} √(a_h a_{h′}))`,
`a_h = 2^(−ξ I_h)`, small `θ > 0` (homogeneous of degree 1, so (P5-SC) holds). (P0a) follows from
(P1a) (`ReadingRelationsP`). Where the axioms do not select: without (P4a) and (P1b) the sizes
are not linked, and `−κ_n ld ∑ 2^(−ξ I_h) + β_n` with any `κ_n > 0`, `β_n` (`κ_1 = κ`, `β_1 = 0`)
satisfies the rest.

### 6.3 Level T [a sketch]

Candidate `FirstTheoremTRound : Prop`: the named hypotheses and the hypotheses of
`FirstTheoremPRoundSum` for `C, I, P`, and
(T1a), (T2a), (T3a), (T5b), (T6), (T7d), (T8-S) for `T`, give
`(TPSecondForm P T 𝒟 ∨ TPThirdForm P T 𝒟) ∧ (AxiomT4a P T 𝒟 → TPThirdForm P T 𝒟)`. Docstring as
`FirstTheoremIPRound`'s, with these hypotheses; the result is that `T` has the second or the third
form of Proposition 5, and the third under (T4a). *Since*: false as stated, under Q1 and Q3
(`not_firstTheoremTRound`); proved with (T8-SC) added (`firstTheoremTRoundSC`; Section 7, X8).

Realised sequences need a chain model with side goals (new, X7): along the play each state has a
side branch that only the believed behaviour under that state's side goals takes, so the
individual powers along the play are set independently in `[0, ∞)`; the last state is terminal,
so its entry lies in the discrete set of the values of `P` at terminal states; with `n` humans
the other entries reach `[−κ ld n, ∞)`. Proof: (1) (T1a): `T = Φ(xs)`; (T2a): continuous,
strictly increasing in each entry. (2) Fix the length `k + 1 ≥ 4` and the last entry; Q1 on the
first `k` entries ((T3a) is the independence of a position): `Φ = G(∑_u f_u(x_u))`. (3) (T5b)
(Koopmans): `f_u = γ^u f`; (T6): `γ < 1`. (4) (T7d) and the translation step: `f` affine or
exponential. (5) (T8-S) with static components: `Φ(xs + c) = Φ(xs) + Φ([c])` for the shifts
`c = κ λ_I ld k` (one human); the shift lemma fixes `G = ∓λ ld` (or linear), and `∑_u γ^u c ≠ c`
for two or more entries excludes the first form. (6) Lengths: (T5b) with first entries of
extreme values (realised with many humans) makes the constants of `G` equal at all lengths.
(7) (T4a): `f` bounded above, as in 4.4, so the third form. Not checked in detail: (2) with the
discrete last entry (fixed, then joined by (T4a) or (T5b)), and (6).

Where the axioms do not select: without (T4a), the second form satisfies (T1a), (T2a), (T3a),
(T5b), (T6), (T7a), (T8-S) [by hand], so these axioms leave the second and the third form, and
others besides (`firstTRound_counter`, which meets (T4a) too), which (T8-SC) excludes; (T4a), with
realised extensions by large values (true under `PPLogSumForm`: `P = κξλ_I ld k` at a
terminal state of one human), selects the third of the two (4.4). Without (T8-S):
`H(∑_u γ^u 2^(−ηx_u))` with
any continuous strictly decreasing `H`. Beside (T8-S) and (T8-SC), (T7d) is not needed
(`firstTSC_forms`).
(T8a) excludes the second and third forms (4.1) and (T4a) the first and second (4.4); (T7c) holds
for every `T` (3.2): none of the three is in the candidate.

### 6.4 Level L [a sketch]

Candidate `FirstTheoremLRound : Prop`: the named hypotheses of `FirstTheoremTRound`, then
`QuasiArithRepLottery → InvariantGeneratorShift →`, the hypotheses of `FirstTheoremTRound` with
(T4a), and (L1a), (L2a), (L3c), (L4a), (L4-SC), (L5-S) for
`L`, give `LPFirstForm T L 𝒟 ∨ LPSecondForm T L 𝒟 ∨ LPThirdForm T L 𝒟`.

Realised laws need a lottery model (new, X9): a root that branches with given probabilities to
chains of X7 with given values of `T`, the root's capabilities set by believed behaviours that do
not depend on the branch probabilities (as in 5.6), so that every finite lottery on `ℝ` is the law
of `T` at some root (under the third form of Proposition 5 the values of `T` cover `ℝ`). Proof:
(1) (L1a): `L = Ψ(ℓ)`. (2) Q1 for lotteries on `ℝ`: monotone and continuous on point masses and
along mixtures by (L2a) (bounded laws), independence from (L3c) by the lottery steps
(`replace_common_part`, `lotteryIndep_of_replace`): `Ψ = F(E u)`. (3) (L4a) on uniform lotteries is
the hypothesis of `InvariantGeneratorShift` (values on the whole line): `u` affine or `±`
exponential. (4) (L5-S) and (T8-S): at `(s, t₂)` the law of `T` is that at `s` shifted by
`c = T(M₂, t₂, [])`, from a discrete set; the shift lemma fixes `F` linear or `∓λ ld`; (L4-SC)
carries it to every number of humans. Not checked in detail: (2) on the realised set, and the
lottery model.

Where the axioms do not select: each of the three forms with `λ > 0` satisfies (L1a), (L2a), (L3a),
(L3c),
(L4a), (L4-S), (L4-SC), (L5-S) [by hand: the shift `c` of `T` raises `λ E T` by `λc` and
`±λ ld E 2^(−ρT)` by `∓λρ c`], so the axioms select none (Section 8, point 3). (L2b) excludes all
three where laws with far atoms of small mass are realised (5.6); (L3b) conflicts with (L2)
(5.5); (L5a) with a form of Proposition 6 excludes the second and third forms of Proposition 5
(4.2); (L4b) holds for every `L` (3.2).

Candidate axioms that select the third form (ruling 112, added without a question; checked by
the main session [by hand]). (L-RA), risk aversion: a spread of the law of `T` that keeps its
mean strictly lowers `L`. `λ E T` is unchanged by such a spread; for `ρ < 0`, `2^(−ρT)` is
convex, so `E 2^(−ρT)` and with it `λ ld E 2^(−ρT)` rise; for `ρ > 0`, `2^(−ρT)` is convex, so
`E 2^(−ρT)` rises and `−λ ld E 2^(−ρT)` falls. So (L-RA) holds for the third form only (a weak
reading, "does not raise", keeps the first form too, and stands beside it as (L-RAw)), for
`λ > 0`, which (L2a) forces (`L` rises with `T`). *Repaired* (S3PS, in Lean, `LSelect.lean`): the
forms ask only `λ ≠ 0`, and for `λ < 0` the second form meets (L-RA) and the third fails it; and
(L-RA), (L-RAw) exclude a form only where a spread is realised. (L-T4),
the analogue of (T4a): raising the value of `T` on a branch of probability `p < 1` from `y₀` to
`y` raises `L` by an amount bounded in `y ≥ y₀` (one-sided: as `y → −∞` the third form tends to
`−∞`). The first form rises by `λ p (y − y₀)`, the second tends to `∞` with `y`; the third tends
to `−λ ld` of the weighted sum over the other branches, a bounded rise. So (L-T4)
holds for the third form only (any `λ ≠ 0`; the exclusion needs a branch with realised values above
every bound). The first theorem of L is stated as the disjunction (point 3), and
beside it with (L-RA) or (L-T4) added, concluding the third form.

### 6.5 New statements proposed (for review)

- `ConflictL3bRaises (K)`: `¬ ∃ C I P T L,` (C2a) `∧` (C3w) `∧` (I1a) `∧` (I2a) `∧` (P1a) `∧` (P2a)
  `∧` (T1a) `∧` (T2a) `∧ LPRaises T L 𝒟 ∧` (L3b), on `roundDomain K` (5.5). Docstring: `K` and its
  instances in the list; the result is that no such objects exist.
- `FindingT8bForms`, repaired per point 1 (4.3; ruling 110): kept as a claim and shown false;
  beside it the repaired claims (a) and (b) of 4.3; and the readings (T8b-h), (L5b-h) of (T8b) and
  (L5b) on pairs of models with a common horizon (`SameHorizon`, as in (P8a)), as further
  candidate axioms, with the forms and the paper's objects checked against them.
- (L-RA), (L-RAw), (L-T4) (6.4; ruling 112) as candidate axioms of the level L, and the first
  theorem of L with (L-RA) or (L-T4) added.
- `PaperL3bFails` and `PaperL2bFails` as theorems (5.5, 5.6); their statements need not change.
- `FirstTheoremPOne`, `FirstTheoremPRoundSum`, `FirstTheoremPRoundMean`, `PPLogSumForm`,
  `PPLogMeanForm`, `FirstTheoremTRound`, `FirstTheoremLRound` (6.2 to 6.4); the lemmas
  `staticCountsModel`, `prodPolicy_isPolicy`, `restLaw_congr`, `prodStatic_restLaw`, the shift lemma
  and the translation step.

## 7. Lean steps

Sizes are estimates. Library unless a declaration names an object of
`SafeAgents/Power/Axioms/Paper.lean` (`paperC`, `paperIP`, `paperPP`, `paperTP`, `paperLP`,
`ldSumPP`, `counterP`), which stays in the trial.

| Step | Declarations | Needs | Lines |
|---|---|---|---|
| W1 | `prodPolicy_isPolicy` | – | 20 |
| W2 | `restLaw_congr` (equal step laws), `addHuman_restLaw` (bystander) [proved] | – | 200 |
| W3 | `isPlay_of_restLaw_pos`; `ReadingRelationsTFirst` (to the library) [proved] | – | 100 |
| W4 | two-state laws under `joint`, plays, `valueLaw` of a point mass [proved] | W1 | 116 |
| W5 | `FindingP5aEmpty`, `FindingT7cEmpty`, `FindingL4bEmpty` (library) [proved] | – | 82 |
| W6 | `ConflictP8Coverage`, `ConflictP8CoverageArch` (core facts factored) [proved] | W1 | 210 |
| W7 | `discSum` lemmas; the five findings of 4.1, 4.2, 4.4, 4.5 (library) [proved] | W1, W4 | 480 |
| W8 | `Duration.FindingTicks` (to the library) [proved] | – | 80 |
| W9 | `staticCountsModel` with `_wf`, `_isStatic`, `_goalCount` | – | 80 |
| W10 | `ldSumPP` lemmas of 3.3, `paperIP_addHuman` (trial) [proved] | W2 | 460 |
| W11 | `FindingPPExpCounter`, `FindingP5eExcludesCounter` (trial) [proved] | W5, W9, W10 | 250 |
| W12 | `PaperPSatisfies`, `PaperPFails` (trial) [proved] | W9, W10 | 185 |
| W13 | `paperIP_prodStatic`, `PaperPCorrected` (trial) [proved] | – | 155 |
| W14 | values at terminal states (5.1); `PaperTLFail`, `PaperTLTerminal` [proved] | W1, W4 | 346 |
| W15 | `prodStatic_restLaw` (library); `PaperTLCorrected` (trial) [proved] | W13 | 480 |
| W16 | `M(q)`, `ConflictL3bRaises` (library); `paperL3bFails` (trial) [proved] | – | 550 |
| W17 | `M(n, k, ε)`, limits; `PaperL2bFails` (trial); far atoms above [proved] | W1 | 1173 |
| W18 | `FindingT8bForms` as decided (point 1; library); ruling 112 [proved] | W1 | 1217 |
| X1 | shift lemma (`Steps.lean`) [proved] | F3 | 108 |
| X2 | translation step (`Translation.lean`) [proved] | F3 | 357 |
| X3 | `addHuman_wf` proved (its trial statement), to the library [proved] | – | 59 |
| X4 | `n`-human profile model (`ProfileN.lean`) [proved] | X3 | 995 |
| X5 | `FirstTheoremPOne` and proof [proved] | X1, W9 | 736 |
| X6 | 6.2: sum form, mean repair, θ-model [proved]; mean [disproved] | X2, X4, X5, X7 | 4138 |
| X7 | chain model with side goals (`Chain.lean`) [proved] | X4 | 873 |
| X8 | `FirstTheoremTRound` [disproved]; `FirstTheoremTRoundSC` [proved] | X1, X2, X6, X7 | 4088 |
| X9 | lottery model (`Lottery.lean`) [proved] | X7 | 1081 |
| X10 | `FirstTheoremLRound`; from the forms and X8's repair; necessity [proved] | X1, X8, X9 | 2312 |
| X10T | X10's claims from `FirstTheoremTRoundSC`, no (T8-SC) [proved] | X7–X10 | 1935 |

Order. Independent, in parallel: W1, W2, W3, W5, W8, W9, W13, X1, X2, X3. Then W4, W6, W10; then
W7, W11, W12, W14, W15, W16; W18 after point 1. The first theorems: X5 after X1; X4 after X3;
X6, X7, X8, X9, X10 in that order. W17 is optional. New theorems and forms (`ConflictL3bRaises`,
the repaired `FindingT8bForms`, the first theorems and their forms, the two claims made theorems)
wait for their review (rule 37); helper lemmas and the proofs of the existing statements do not. The
status paragraphs below stand in the order in which they were written: where a later one proves or
disproves a claim that an earlier one calls open, the later one holds.

**Status of W4, W7 and W14** (17 December 2026) [proved in Lean, standard axioms only], in the
new file `SafeAgents/Power/Axioms/TForms.lean` (imported by `SafeAgents/Power.lean`), and for
what names the paper's objects in `Trial/Power/Axioms/Findings.lean`. W4:
`twoStateModel_stepLaw_joint`, `twoStateModel_restLaw_joint` and the same at `(s, s)` of a
product (`twoStateModel_prod_stepLaw_joint`, `twoStateModel_prod_restLaw_joint`): `joint` is the
point mass on `[()]`, as under every goal, so the laws of U2 apply; the plays
`twoStateModel_isPlay` (`s, [t]`) and `twoStateModel_prod_isPlay` (`(s, s), [(t, t)]`); and
`valueLaw_pure`. W7: `discSum_nil`, `discSum_cons`, `discSum_singleton`,
`discSum_append_singleton`, `discSum_nonneg`; the five findings of 4.1, 4.2, 4.4 and 4.5, moved
with their statements unchanged and their docstrings changed only in status (in
`FindingT7aExcludesFirst` the remark on the other forms is tagged [by hand]); the trial copies
are deleted. The private helpers `tforms_pp_zero` (`P = 0` at the four states of `A` and
`A × A`, from (C3w), (I1a), (P1a) and (P8a), `SameHorizon` from `twoStateModel_oneShotAt`) and
`tforms_tpAt_zero` (both plays realise `(0, 0)`), over any ordered field, serve 4.1 and 4.2. In
`FindingT4aForms` the second form is bounded through `ld(S + a) ≥ ld a` with `S ≥ 0`
(`discSum_nonneg`), so `xs ≠ []` is not needed. W14, library: `RoundModel.prod_terminal_of_left`,
`RoundModel.prod_goalCount` (the pair goals that contain a pair number `k₁ k₂`),
`RoundModel.sum_ite_target`, `RoundModel.goalCount_pos` (by coverage) and
`RoundModel.expect_restLaw_terminal`; trial, private: `tforms_paperC_terminal`,
`tforms_paperIP_terminal` (`I^E = ld k` at a terminal state, for `ζ ≠ 0`),
`tforms_paperPP_single` (`P^E = ξ I^E` for one counted human), `tforms_paperTP_nil`
(`T^E(s, []) = η P^E`) and `tforms_paperLP_terminal` (`L^E = ρ T^E(s, [])`); `PaperTLFail` and
`PaperTLTerminal` are proved in place, their docstrings changed only in status. Of `PaperRange`
they use `γ_r > 0` and `ρ > 0` (`PaperTLFail`) and `ζ ≠ 0` (`PaperTLTerminal`). The line counts
include the docstrings of ruling 102.

**Status of W2, W3, W5, W10, W11 and W12** (17 December 2026) [proved in Lean, standard axioms
only]. W2 and W3, in the new file `SafeAgents/Power/Axioms/RestLaw.lean` (imported by
`SafeAgents/Power.lean`): `RoundForm.restLawAux_congr` and `RoundForm.restLaw_congr` (two round
forms with the same terminal states, the same rank at the start and, at every non-terminal state,
the same step law as a finitely supported measure have the same law of the rest);
`RoundModel.addHuman_restLaw` (adding a human keeps the law of the rest if the new joint law, cut
to the old humans, is the old one at every non-terminal state), with `addHuman_restLaw_cond` and
`addHuman_restLaw_joint` for the laws that `KeepsOldBehaviour` fixes;
`RoundModel.restLawAux_isPlay` and `RoundModel.isPlay_of_restLaw_pos`, stated for every joint law
`ν` with `IsJoint` (4.6 uses it for `joint`). `ReadingRelationsTFirst` and the three findings of
3.2 are moved to `SafeAgents/Power/Axioms/Findings.lean` with their statements unchanged and their
docstrings changed only in status; the trial copies are deleted. W10, in the new trial file
`Trial/Power/Axioms/PaperP.lean`: `ldSumPP_ppAt`, `ldSumPP_ppIncreasing` and
`ldSumPP_axiomP0a`, `…P1a`, `…P2a`, `…P3a`, `…P3b`, `…P4a`, `…P5e`, `…P6a`, `…P7a`, with the
hypotheses on `f` of 3.3 (positive; strictly decreasing and continuous for (P2a); strictly convex
for (P6a); `2 f(x₂) ≤ f(x₁)` at some `x₁ < x₂` for (P7a); every shift a positive factor for
(P5e); limit 0 at `+∞` for (P4a), there with `I = paperIP γh ζ`); `paperC_addHuman` and
`paperIP_addHuman` (from `addHuman_restLaw_cond`). W11 and W12: the four statements are proved in
place, their docstrings changed only in status, through the helpers `paperP_…` of `PaperP.lean`:
the static models of W9 give `I^E = ld k` (`paperP_paperIP_staticCounts`), and
`paperP_not_ppExpForm`, `paperP_not_axiomP5e` and `paperP_not_axiomP1b` follow 3.4 to 3.6. For
(P8o) the step through (I7o) in 3.6 is not used as it stands: `¬ AxiomI7o` in `PaperIFails` does
not say that the counter-example has one human, and (P8o) speaks of one-human models only.
`paperP_not_axiomP8o` computes instead, on `B` and on `B × B` (both one-shot at the start),
`P^E = ξ ld(1 + γ_h^ζ) > 0`, so that (P8o) would ask `x = 2x` with `x > 0`. Of the ranges,
`FindingPPExpCounter` uses `0 < γh < 1` (through `PaperCSatisfies`, for (P5a)),
`FindingP5eExcludesCounter` none, `PaperPSatisfies` `ξ > 0`, and `PaperPFails`, for (P8o) only,
`γh > 0`, `ζ > 1` and `ξ > 0`. The line counts include the docstrings of ruling 102.

**Status of W18 and of rulings 110 and 112** (17 December 2026) [proved in Lean, standard axioms
only]. In the new file `SafeAgents/Power/Axioms/T8b.lean` (imported by `SafeAgents/Power.lean`):
`FindingT8bForms` is moved there as a claim (`def … : Prop`) with its statement unchanged and its
docstring changed in status, and disproved (`not_findingT8bForms`) on the counter-model of 4.3
(`t8bP`; `t8bT`, of the first form with `λ = 1`, `γ_r = 1/2`; the chain `t8bChain` without a
horizon; `staticCountsModel`); the trial copy is deleted. Beside it the repaired claims: (a)
`FindingT8bFormsCIP`, with (C2a), (C3w), (I1a) and (P1a) added, through the static one-state
model `t8bAt M s` with the goal memberships of `s` (the step of 4.3, with one state in place of
two), which makes `P` add at every pair of terminal states (`t8b_ppAddsTerminal`); (b)
`FindingT8bFormsPAdd`, with that additivity (`PPAddsTerminal`) in place of (P8a). The readings
`AxiomT8bh` (in `T.lean`) and `AxiomL5bh` (in `L.lean`) stand beside (T8b) and (L5b), which imply
them. The verdicts: with (P8a) all three forms of Proposition 5 meet (T8b-h)
(`FindingT8bhForms`); with (T8b-h) all three forms of Proposition 6 meet (L5b-h)
(`FindingL5bhForms`), and with (T8b) they meet (L5b) (`FindingL5bForms`); so neither reading
separates the forms. The paper's `paperTP` and `paperLP` meet both (`PaperT8bh`, in the new trial
file `Trial/Power/Axioms/PaperT8b.lean`, from `PaperTLTerminal`). Ruling 112: `SpreadsLaw`,
`AxiomLRA`, `AxiomLRAw` and `AxiomLT4` in `L.lean`, read on the realised laws; the verdicts in the
new file `SafeAgents/Power/Axioms/LSelect.lean`. (L-RA) and (L-RAw) are vacuous where no spread
of a realised law is itself realised, so the exclusions assume one. The forms allow every
`λ ≠ 0`, and the sign decides: the first form meets (L-RAw) and fails (L-RA)
(`FindingLRAFirst`); the second meets (L-RA) for `λ < 0`, and (L-RAw) only for `λ < 0`
(`FindingLRASecond`); the third meets (L-RA) for `λ > 0`, and (L-RAw) only for `λ > 0`
(`FindingLRAThird`). So "(L-RA) holds for the third form only" (6.4) is false as worded; it holds
for the forms with `λ > 0`, and so does "(L-RAw) for the first and third". (L-T4) is read as
`|v − v₀| ≤ B` for `y ≥ y₀`: the third form meets it for every `λ ≠ 0` (`FindingLT4Third`), and
it excludes the first and second where a branch takes values beyond every bound
(`FindingLT4Forms`). The line counts include the docstrings of ruling 102.

**Status of X2, X3, X4 and X7** (17 December 2026) [proved in Lean, standard axioms only]. X2,
in the new file `SafeAgents/Axiomatics/Translation.lean` (imported by
`SafeAgents/Axiomatics.lean`): `translation_affine_or_exp`, the translation step of 6.2 (`f`
continuous and strictly increasing on `[0, ∞)` with `f(y + t) = A(t) f(y) + B(t)` for all
`y, t ≥ 0` is `a y + b` with `a > 0`, or `a e^(r y) + b` with `a r > 0`);
`translation_affine_or_exp_of_dense`, with the relation for a dense set of shifts `c > 0` only,
as step (5) uses it; and `translation_affine_or_exp_of_ld`, for the shifts `c ld k`, `k ≥ 1`. The
proof differs from the sketch at one point: with `p = B(t₀)/(1 − A(t₀))` the multiplier
`E(t) = (f(t) − p)/(f(0) − p)` is multiplicative and `E(t) = E(t/2)² > 0`, and F3 on `ln E` gives
the exponential. X3: `RoundModel.addHuman_wf` is proved and moved to
`SafeAgents/Models/Domains/Operations.lean` with its statement unchanged and its docstring changed
only in status; the trial copy is deleted. X4, in the new file
`SafeAgents/Power/Axioms/ProfileN.lean`: `profileNModel` (R3 for `n + 1` humans, 6.1) with
`profileNModel_capProfile` (the profile `1 ::ₘ vss h` on `V₀`), `profileNModel_ip_realised`
(every family of powers in `[0, ∞)` at the root) and `profileN_ppAt` (every non-empty finite
multiset of `[0, ∞)` is a realised profile, `PPAt`), both under (C2a) to (C5a) with `I` of the form
of `IPLogForm`; the bystander `RoundModel.addBystander M a k`
(`addHuman` with the menu `[a]` and `k` goals of all states), with `addBystander_wf` (from X3),
`addBystander_keepsOld`, the old capabilities and powers kept, and the power `λ ld k` of the
bystander; `profileN_realised` puts them together. The bystander's power is `λ ld k`, not any
value: in a fixed model its believed behaviour is that of the old humans, so its capabilities
take finitely many values [by hand]; these powers are unbounded, as (P4a) needs.
`KeepsOldBehaviour` asks the image under `List.take n` at every state, the terminal ones
included, so `addBystander_keepsOld` asks that the laws of the model charge lists of length `n`
only; at a model whose laws charge a longer list somewhere no addition keeps the old behaviour,
and (P4a) holds there vacuously [by hand]. X7, in the new file
`SafeAgents/Power/Axioms/Chain.lean`: `chainModel` (the nodes `0, …, L`; at the node `u` the side
branches of the entries of `vss u`; under a side goal of the node `u` the human 0 takes its branch
at `u` and quits elsewhere, under a final goal `{node L}` it quits), with `chainModel_isPlay`,
`chainModel_restLaw_joint` (the play along the chain has probability 1 under `joint`),
`chainModel_tpAt` (`TPAt` and `TPAtProb` for every `P` and `T`), `chainModel_ip`,
`chainModel_ip_last` and `chain_realised`: under (C2a) to (C5a), where `I` has the form of
`IPLogForm`, every family
`xs u h ≥ 0` at the nodes `u < L` is realised along the play, and at the last node, terminal, the
power of `h` is `λ ld (1 + j_h)` for any `j_h ≥ 0`. The entries lie in `[0, γ_C]`: an entry 1
needs a goal of all states, which would count at every node. The line counts include the
docstrings of ruling 102.

**Status of W6, W8, W13, W15 and W16** (17 December 2026) [proved in Lean, standard axioms only].
W6, in `SafeAgents/Power/Axioms/Conflicts.lean`: `conflictP8CoreFacts` (from the profiles of `B`,
`X`, `B × B`, `B × X`: the same power of `B` and `X` at `s`, different powers of `B × B` and `B × X`
at `(s, s)`), shared by `conflictI7Core` (its proof now goes through it) and the new core
`conflictP8Core` (with (P1a), the monotonicity part of (P2a) for the one counted human and (P8o));
the private `conflictP8EqOfC4a` and `conflictP8EqOfC1a` give the two equalities of the core lemmas
from (C4a) and from (C1a), for all four conflicts. `ConflictP8Coverage` and `ConflictP8CoverageArch`
are moved there with their statements unchanged and their docstrings changed only in status; the
trial copies are deleted. W8, in `SafeAgents/Power/Axioms/Duration.lean`: `Duration.FindingTicks`,
through the private `findingTicks_normalForm` (a value of `T` realised at a sequence with durations
in ℕ is realised, the same, at its tick sequence), moved with its statement unchanged and its
docstring changed only in status; the trial file of the same name kept only its overview and was
deleted on 26 December 2026. W13, in the trial: `paperIP_prodStatic` (in `M₁.prodStatic M₂` under
the static policy, `I^E(s, t₂) = I^E(s) + ld k`, `k` the number of goals of the human that contain
`t₂`), through the private `prodStatic_ldSumIP`; the private `prodStatic_paperPP` (`P^E` gains `ξ ld
k`); `PaperPCorrected` is proved in place. W15: in the new file
`SafeAgents/Power/Axioms/ProdStatic.lean` (imported by `SafeAgents/Power.lean`),
`prodStatic_stepLaw_fst`, `prodStatic_restLawAux`, `prodStatic_restLaw` (from `(x, t₂)` the law of
the rest is that of `M₁` from `x`, each state paired with `t₂`), `prodStatic_restLaw_joint` and
`prodStatic_restLaw_cond`; `restLaw_congr` is not needed, the types of states being different. In
the trial, private: `prodStatic_discSum_mul`, `…_discSum_pos`, `…_expect_pos`, `…_rpow_add`,
`prodStatic_paperTP` (`T^E` gains `η ξ ld k`), `prodStatic_paperLP` (`L^E` gains `ρ η ξ ld k`) and
their values in the static model (`prodStatic_paperPP_static`, `…_paperTP_static`,
`…_paperLP_static`); `PaperTLCorrected` is proved in place. W16, in `Conflicts.lean`: `L3bState`,
`L3bGoal`, `l3bTarget`, `l3bModel` (`M(q)` of 5.5), `l3bModel_wf`, `…_adm`, `…_isPlay`, `…_restLaw`,
`…_valueLaw`, `…_capProfile`, `…_lpAt`, the core `l3bCore` (with `X`, `Y` the same in `M(1/4)` and
`M(3/4)`, `L(1/4) < L(3/4)` contradicts (L3b)) and the new statement `ConflictL3bRaises` of 6.5,
proved; of (I2a), (P2a) and (T2a), stated in full, only the monotonicity parts are used. In the
trial: `theorem paperL3bFails : PaperL3bFails`, through the private `l3bPaperIP`, `l3bPaperPP`,
`l3bPaperTP` (`X = −ld(a + γ_r a)`, `Y = −ld(a + γ_r)`, `a = 2^(−ηξ)`) and `l3bPaperLP`, and
`l3bCore`; the docstring of `PaperL3bFails` changed in status (the four laws are realised by
`M(q)`). Of `PaperRange`, `paperL3bFails` uses all but `γ_r < 1`. The line counts include the
docstrings of ruling 102.

X1, X5 and X6 (wave 6). X1: `shift_linear` in `SafeAgents/Axiomatics/Steps.lean` (with the
private `shift_dense`), as in 6.1. X5, in the new file `SafeAgents/Power/Axioms/FirstP.lean`:
`FirstTheoremPOne`, stated as in 6.2, and its proof `firstTheoremPOne`, through `firstPF` (the
dependence on one-human profiles), `firstP_shift` ((P8-S) at the product of R3 with R4 in `k`
goals) and `shift_linear`; the static component is R4 (`staticModel ℝ 1 k`), the one-human case
of `staticCountsModel`. Its necessity (`firstPOne_necessity`, the aggregate `sumPP I (κ ·)`) and
independence (`firstPOne_indep_sq` and `firstPOne_indep_affine` fail (P8-S) only,
`firstPOne_indep_zero` fails (P2a) only) are theorems. X6, in the new file
`SafeAgents/Power/Axioms/FirstPRound.lean`: the forms `PPLogSumForm` and `PPLogMeanForm` and the
claims `FirstTheoremPRoundSum` and `FirstTheoremPRoundMean`, stated as in 6.2 (the claims, open,
in `Trial/Power/Axioms/FirstPRound.lean`, moved there by the main session); the claims are
[open]: steps (1) (`profileN_ppAt`, X4) and (2) are in Lean, the steps from (3) on are not
carried out. Necessity: `firstPRoundSum_necessity` (`logSumPP` satisfies (P1a), (P2a), (P8-S),
(P3a), (P4a) and (P5-SC)), `firstPRoundMean_necessity` (`logMeanPP` satisfies (P1a), (P2a),
(P8-S), (P1b), (P3a), (P5-S), (P5-SC) and (P7a)) and `logMeanPP_not_axiomP4a`. Independence for
the sum form: without (P4a) the mean form (`firstPRoundSum_indep_mean`), without (P5-SC) `Ψ ∘`
the sum form (`firstPRoundSum_indep_kink`), without (P8-S) the sum form plus a constant
(`firstPRoundSum_indep_shift`); without (P3a), the `θ`-model, [by hand]. Every theorem uses the
standard axioms only.

**Status of W17** (17 December 2026) [proved in Lean, standard axioms only]. The limits and the
Lévy bound of 5.6 were checked by hand first and hold as sketched. In the new file
`SafeAgents/Power/Axioms/L2b.lean` (imported by `SafeAgents/Power.lean`): `L2bState`,
`l2bTarget`, `l2bModel` (`M(n, k, ε)`, with `n + 1` humans), `l2bModel_wf`, `…_adm`,
`…_restLaw`, `…_valueLaw`, `…_lpAt`; `l2b_counts`, in place of the limits (`ld(n + 1)` within
`δ` of `ξ ld(k + 1)` and beyond any bound); `l2b_nearLaw` (`(1 − ε) δ_x + ε δ_y` is within `δ`
of `δ_x₀` for `|x − x₀| < δ`, `0 ≤ ε ≤ δ`); and, by ruling 112, `FarAtomsBelow`,
`FarAtomsAbove` and the finding `FindingL2bForms`: where `δ_x₀` and laws `(1 − ε) δ_x + ε δ_y`
with `x` near `x₀`, `ε` small and fixed and `y` beyond every bound below (above) are realised,
(L2b) excludes the first and the third (the first and the second) form of Proposition 6, for
every `λ ≠ 0`. In the trial: `PaperTL2bForms` (with the paper's `T` the models realise far atoms
below `δ_τ₀`, `τ₀ = −ld(1 + γ_r)`, so (L2b) excludes the first and the third form for every
`L`) and `theorem paperL2bFails : PaperL2bFails`, through the private `l2bPaperIP`, `…PP`,
`…TP`, `…XY`, `l2bPaperFar` and `l2bPaperThird` (`paperLP` has the third form with `λ = 1`); the
docstring of `PaperL2bFails` changed in status. Departures from 5.6: the `k` goals are `{r, a}`,
not `{a}`, so every capability at `r` and `a` is 1 and `T(r, [a]) = τ₀ + η(ξ ld(k + 1) −
ld(n + 1))` exactly; `ε` is fixed before the counts, in place of `ε_n = n^(−ηρ/2)`; the base law
`δ_τ₀` is that of `M(0, 0, 0)`, not of `A`. Of `PaperRange`, `paperL2bFails` uses `ζ ≠ 0`,
`ξ > 0`, `γ_r > 0`, `η > 0` and `ρ > 0`. That the paper's `T` realises far atoms above as well
(goals `{r, b}` in number beyond `(n + 1)^(1/ξ)` send `Y` to `+∞` with `X` near `τ₀`), so that
(L2b) excludes the second form with it too, is [by hand] only (proved later in wave 8, by other
models: `PaperTL2bFormsAbove`). The line counts include the docstrings of ruling 102.

**Status of X8** (17 December 2026) [disproved in Lean, standard axioms only]. `FirstTheoremTRound`,
stated as in 6.3 in the new trial file `Trial/Power/Axioms/FirstTRound.lean`, is false as stated
(ruling 108): `not_firstTheoremTRound` refutes it under Q1 and Q3, with `paperC (1/2)`, `I = ldSumIP
(paperC (1/2)) id`, `P = logSumPP I 1 1` and the counter-model `firstTCounterTP I`. Every hypothesis
on `T` but (T8-S) is kept by a continuous strictly increasing change of the scale of `T`, and (T8-S)
reads only sequences with one counted human, whose entries are `≥ 0` under the log-sum aggregate.
The counter-model is `Ψ'(E)`, `E` the certainty equivalent `−ld ∑_u 2^(−u) 2^(−x_u)` (`γ_r = 1/2`,
`η = 1`) and `Ψ'` the identity on `[−1, ∞)` and `v ↦ 2 v + 1` below; on one-human sequences `E >
−1`, so (T8-S) holds, as do (T1a), (T2a), (T3a), (T5b), (T6), (T7d) and (T4a); four and eight humans
in one goal each at R4 give `[−2] ↦ −3` and `[−3] ↦ −5`, on no line through 0, so neither the second
nor the third form (`t8b_forms_single`). The sketch breaks at (5) and (6): (T8-S) fixes the cardinal
scale only on one-human sequences. The theorem with `PPLogSumForm` in place of the hypotheses on
`P`, planned as the first part of the proof, is false by the same model (`logSumPP I 1 1` has
`PPLogSumForm`), so it was not stated, nor `firstTheoremTRound_of_PRoundSum`. In the new file
`SafeAgents/Power/Axioms/FirstT.lean` (imported by `SafeAgents/Power.lean`): the certainty
equivalent `firstTCE` and its lemmas, the object `firstTTP P H γ η = H ∘ E` with (T1a), (T2a),
(T3a), (T5b), (T6), (T7a), (T7d), (T4a) (`η > 0`) and (T8-S); necessity
`firstTRound_necessity_third` (the third form meets all the hypotheses on `T` and (T4a)),
`firstTRound_necessity_second` (the second form meets them) and `firstTRound_second_not_T4a` (it
fails (T4a), on the chain model of X7); the counter-model `firstTRound_counter`; independence of
(T8-S), `firstTRound_indep_T8S` (`T = E + 1`: all the other hypotheses and (T4a), not (T8-S),
neither form). By ruling 112, the candidate axiom (T8-SC) (`AxiomT8SC`, as (P5-SC) for `T`: a static
component in which every counted human has `k` goals changes `T` along a trajectory by an amount
that depends on the number of counted humans and on `k` only), met by both forms where `P` satisfies
(P5-SC) (`firstTTP_axiomT8SC_lin`) and failed by the counter-model (`firstTCounter_not_T8SC`); the
repaired claim `FirstTheoremTRoundSC` (`FirstTheoremTRound` with (T8-SC)) is stated in the trial
[open]. X10 (`FirstTheoremLRound`) rests on X8 and should be read with this finding. The line counts
include the docstrings of ruling 102.

**Status of X6** (17 December 2026) [sum form proved; mean form disproved, repaired and proved; in
Lean, standard axioms only]. `FirstTheoremPRoundSum` moved verbatim from the trial to the new file
`SafeAgents/Power/Axioms/FirstPRoundSum.lean` and is proved there (`firstTheoremPRoundSum`, under Q1
and Q3). The aggregate as a function of the realised profile (`pRoundF`) is continuous, strictly
increasing and independent in each entry by (P2a) and (P3a); Q1 at each size `N ≥ 3` gives one
generator `h` (`pRound_sumRep`, with U5); (P5-SC) keeps equal aggregates equal under the shifts `λ
ld k` and makes the aggregate affine on the diagonal (X1), so `h` is affine or exponential
(`pRound_gen`, X2 with U4); (P4a) with the bystander of X4 keeps `Φ{z, 0, …, 0}` below `Φ{0, …, 0} +
1` and so excludes the unbounded generators, which gives `h = c (1 − 2^(−ξ x))` and `Φ = β − κ' ld
S` at each size (`pRound_formN`); (P4a) passes the form to the smaller sizes (`pRound_descent`), and
`FirstTheoremPOne` with `{0, 0}` gives `β = 0` and one `κ'` and `ξ` (`pRound_logSum`). Departure:
the sizes are linked by (P4a), not by one `f` and one `G` through U4. `FirstTheoremPRoundMean` is
false as stated (ruling 108): `AxiomP7a` lets the witness `x₁` be negative, while every realised
power is `≥ 0`, so (P7a) holds emptily for every aggregate (`pRound_axiomP7a`); the arithmetic mean
`pRoundMeanPP` meets (P1a), (P2a), (P8-S), (P1b), (P3a), (P5-S) and (P7a), but `{1}` and `{0, 2}`
both have the mean 1, so it does not have `PPLogMeanForm` (`firstPRoundMean_counter`, in the new
file `SafeAgents/Power/Axioms/FirstPRoundMean.lean`); `not_firstTheoremPRoundMean` (new trial file
`Trial/Power/Axioms/FirstPRoundPaper.lean`, with `paperC (1/2)` and `paperIP (1/2) 2`, by
`not_firstTheoremPRoundMean_of` of the trial file) refutes the claim under Q1 and Q3. By ruling 112,
the reading (P7a) at realised powers (`AxiomP7aNonneg`, `0 ≤ x₁`), met by the log-mean form
(`outerSumPP_axiomP7aNonneg`), and the repaired claim `FirstTheoremPRoundMeanNonneg` (the claim with
(P6a) or this reading), proved (`firstTheoremPRoundMeanNonneg`): at each size `N ≥ 3`, Q1, (P5-S) at
two nodes of one chain model (X7) with the continuity of (P2a), and (P6a) at `{2, 0, …}` against
`{1, 1, …}` or the bound of the new reading give `h = c (1 − 2^(−ξ_N x))`; the diagonal `Φ(N × {u})
= κ u` ((P1b) with `FirstTheoremPOne`) gives `−(κ / ξ_N) ld (S / N)`; (P1b) with the profiles `{j,
0, 0}` and a limit makes `ξ_N` one rate. The line counts include the docstrings of ruling 102.

**Status of X9 and X10** (17 December 2026) [X9 proved; X10: the library theorems proved, the claims
open; in Lean, standard axioms only]. X9, in the new file `SafeAgents/Power/Axioms/Lottery.lean`
(imported by `SafeAgents/Power.lean`): the lottery model `lotteryModel` (at the root the human 0
picks one of `m` branches, each a copy of the chain model of X7; the probabilities `ps` enter the
law without a goal only, and under every goal all humans quit at the root, so the capabilities do
not depend on `ps`, as in 5.6), `lotteryModel_wf`, `lotteryModel_adm`, the capabilities and
individual powers at the root and in the branches, and `lottery_realised`: under (C2a) to (C5a),
where `I` has the form of `IPLogForm`,
`P` is a function of the profile and `T` a function of the sequence of `P`, the law of `T` at the
root is `∑_i ps i δ` of its values along the branches. X10, in the new file
`SafeAgents/Power/Axioms/FirstL.lean` (imported by `SafeAgents/Power.lean`), with `IPLogForm`,
`PPLogSumForm` and `TPThirdForm` in place of the hypotheses on `I`, `P` and `T` (with (C2a) to (C5a)
and (I7-S)): every finite lottery on ℝ is the law of `T` at a root (`firstL_real`: one step per
branch, all humans alike, enough humans for the lower end of the lottery), so step (2) holds on all
lotteries; steps (1) to (4) (`firstLOfLaw`, `firstL_rep`, `firstL_generator`, `firstL_prod_law`,
`firstL_K0`, `firstL_K_shift` with `shift_linear`) give `firstL_forms_pos` (one of the three forms
of Proposition 6, with `λ > 0`), `firstL_forms` (the conclusion of `FirstTheoremLRound`), and with
`LSelect.lean` `firstL_forms_RA` ((L-RA): the third form with `λ > 0`) and `firstL_forms_T4`
((L-T4): the third form). Necessity in part, `firstL_forms_necessity`: each form with `λ > 0` meets
(L1a), the raising part of (L2a), (L3c) and (L4a); the continuity part of (L2a), (L4-SC) and (L5-S)
are not checked in Lean (proved later in wave 8: `firstL_forms_necessity_full`). (T8-S) is not used;
(T4a) enters through the third form of `T`. Departure: the library theorem takes the third form of
Proposition 5, which `FirstTheoremTRound` concludes under (T4a), a hypothesis of the claim, not "the
second or the third". In the new trial file `Trial/Power/Axioms/FirstLRound.lean` (no `sorry`; now
`SafeAgents/Power/Axioms/FirstLRound.lean`): the
claims `FirstTheoremLRound`, `FirstTheoremLRoundRA` and `FirstTheoremLRoundT4` [open];
`FirstTheoremTRound` being false, `firstTheoremLRound_of_TRound` is not given. The counter-model of
X8 does not refute `FirstTheoremLRound` [by hand: with the kinked `T` every lottery is realised;
(L1a) to (L4a) give `Ψ = F(E f)` with `f` affine or exponential, (L4-SC) on point masses with (L5-S)
makes `Ψ δ_x` linear in the unkinked value, and (L4-SC) then fails at laws with mass on both sides
of −1, so no `L` meets the hypotheses on `L`]. By ruling 112, beside them, `FirstTheoremLRoundSC`,
`FirstTheoremLRoundSCRA` and `FirstTheoremLRoundSCT4` ((T8-SC) added), which follow from
`FirstTheoremTRoundSC` (`firstTheoremLRoundSC_of_TRoundSC` and its two variants, proved, with
`firstTheoremIPRound` and `firstTheoremPRoundSum`) and are open with it. The line counts include the
docstrings of ruling 102.

**Status of X10 without (T8-SC)** (17 December 2026) [`FirstTheoremLRound`, `…RA` and `…T4`
proved from `FirstTheoremTRoundSC`, which is open; in Lean, standard axioms only]. The hypotheses
on `L` do not give (T8-SC) to `T` itself but to `T' = K ∘ T`, `K x = Ψ δ_x`, in the new file
`SafeAgents/Power/Axioms/FirstLT.lean` (imported by `SafeAgents/Power.lean`): every play has
its sequence of `P` reproduced by a chain model of X7 with one trajectory
(`firstLT_reproduce`), so every point law at a value of `T` is realised (`firstLT_lpAt`) and
(L2a) makes `K` strictly increasing and continuous along the values of `T`; (T1a), (T2a),
(T3a), (T5b), (T6), (T7d), (T4a) pass to `T'`, (T8-S) with (L5-S), and (T8-SC) holds for `T'` by
(P5-SC) and (L4-SC) whatever `T` is (`firstLTTP_axiomT1a` to `firstLTTP_axiomT8SC`). Back to
`T` (`firstLT_third`): where `T'` has the third form, `G = K⁻¹` is defined on ℝ, strictly
increasing and continuous, and the law of `T` is the image under `G` of that of `T'`
(`firstLT_law`); (T8-S) with `shift_linear` makes `G` affine on `[−λ_T ld γ, ∞)`
(`firstLTG_shift`); (L4-SC), (L4a), the raising part of (L2a) and the intermediate value theorem
extend `G (z + c) = G z + κ' c` to all `z` (`firstLTG_core`), and the static model with one goal
gives `G 0 = 0`, so `T = κ' T'`, `κ' > 0`, has the third form. In the trial
`Trial/Power/Axioms/FirstLRound.lean`, `firstTheoremLRound_of_TRoundSC`,
`firstTheoremLRoundRA_of_TRoundSC` and `firstTheoremLRoundT4_of_TRoundSC` apply
`FirstTheoremTRoundSC` to `T'` and conclude with `firstL_forms`, `firstL_forms_RA`,
`firstL_forms_T4`; the claims are open with `FirstTheoremTRoundSC`, and a counter-model to them
would make `T'` one to `FirstTheoremTRoundSC` with (T4a). No proof without the level T was found.
The range: steps (2) and (3) of 6.4 (`firstL_rep`, `firstL_generator`, `firstL_cont_single`) need
only `∀ ℓ ∈ finLotteries univ, ∃ v, LPAt T L (roundDomain ℝ) ℓ v`, not the form of `T`; step
(4) also needs the shift of the law of `T` by a static component (`firstL_prod_law`). Under the
claim's hypotheses alone that range is not given [by hand: a continuous increasing image of the
third form, the identity on the values with one counted human and bounded below, meets the
hypotheses on `T` and realises lotteries on a half-line only]; here the range of `T'` (from its
third form, `firstL_realise_law`) with the image identity `firstLT_law` suffices
(`firstLT_lpAt_G`). The line counts include the docstrings of ruling 102.

**Status of X8, the repaired claim** (17 December 2026) [`FirstTheoremTRoundSC` proved; in Lean,
standard axioms only, under Q1 and Q3]. `FirstTheoremTRoundSC` moved verbatim from the trial to
the new file `SafeAgents/Power/Axioms/FirstTSC.lean` and is proved there (`firstTheoremTRoundSC`):
`firstTheoremIPRound` and `firstTheoremPRoundSum` give `IPLogForm` and `PPLogSumForm`, and
`firstTSC_forms` gives the forms from them with (C2a) to (C5a), (I7-S), (T1a), (T2a), (T3a),
(T5b), (T6), (T8-S) and (T8-SC); (T7d) is not used. The analytic part, in the new file
`SafeAgents/Power/Axioms/FirstTSCCore.lean` (both files imported by `SafeAgents/Power.lean`),
works on `Φ`, the value of `T` as a function of the realised sequence (`firstTSCΦ`, by (T1a)),
with the realised values `e(N, k) = −κ ld N + κ ξ λ ld k` of `N` counted humans with `k` goals
each. (T8-SC) with the static components `staticModel ℝ N j` shifts all entries by `κ ξ λ ld j`
and changes `Φ` by an amount that does not depend on the sequence; with (T8-S) this gives
`Φ [e] = s e` at every `N` (step (1), `firstTSC_single`), the scale that (T8-S) alone does not
fix. The pairs with one counted human define `Θ z v = v + ω (z − v)`, continuous, strictly
increasing and translation-equivariant, with `Φ [z, e(N, k)] = s Θ z (e(N, k))` (step (2), the
discrete last entry by the density of the values `e(N, k)`, `firstTSC_pair`) and, by (T5b),
`Φ (z :: xs) = s Θ z (Φ xs / s)` (`firstTSC_cons`); (T3a) passes to `Θ` on all reals
(`firstTSC_transfer_last`, `firstTSC_transfer_mid`, `firstTSC_transfer_cross`). Q1 on
`Θ x₀ (Θ x₁ x₂)` gives an additive representation (step (3)); its uniqueness (U4) and X2 make
`Θ` exponential or affine (steps (4) and (5), `firstTSC_shape`); the comparison of a pair with a
triple ((T3a) across lengths) excludes the affine case and gives the weight 1 of the first entry,
(T6) gives `γ < 1` (step (6)), and induction gives `T = s · firstTCE γ η` on the realised
sequences (step (7), `firstTSC_core`); `η < 0` is the second form, `η > 0` the third, and (T4a)
excludes `η < 0` (`FindingT4aForms`). Independence of (T8-SC): `firstTSC_indep_T8SC` (the
log-sum aggregate and the counter-model of X8 meet every other hypothesis on `P` and `T`, (T4a)
included, fail (T8-SC) and have neither form), and `not_firstTheoremTRound` refutes the claim
without (T8-SC). With the claim proved, `FirstTheoremLRoundSC`, `FirstTheoremLRoundSCRA` and
`FirstTheoremLRoundSCT4`, and through `SafeAgents/Power/Axioms/FirstLT.lean` also
`FirstTheoremLRound`, `FirstTheoremLRoundRA` and `FirstTheoremLRoundT4`, follow
(`firstTheoremLRoundSC_of_TRoundSC`, `firstTheoremLRound_of_TRoundSC` and their variants, in the
trial `Trial/Power/Axioms/FirstLRound.lean`). The line counts include the docstrings of ruling
102.

**Status of the first theorems of T and L** (17 December 2026) [proved in Lean, standard axioms
only, under Q1, Q3, Q1 for lotteries and Q2]. The six claims of X10 and X10T moved verbatim from
the trial to the new file `SafeAgents/Power/Axioms/FirstLRound.lean` (imported by
`SafeAgents/Power.lean`), with their compositions, and are proved there from
`firstTheoremTRoundSC`: `firstTheoremLRound`, `firstTheoremLRoundRA`, `firstTheoremLRoundT4`
(without (T8-SC)) and `firstTheoremLRoundSC`, `firstTheoremLRoundSCRA`, `firstTheoremLRoundSCT4`
(with it). The trial file `Trial/Power/Axioms/FirstLRound.lean` is deleted. So the levels C, I,
P, T and L each have a proved first theorem on the Round domain: `FirstTheoremGAC`,
`FirstTheoremIPRound`, `FirstTheoremPRoundSum` (and `FirstTheoremPRoundMeanNonneg`),
`FirstTheoremTRoundSC` and `FirstTheoremLRound`; the claims as first stated that are false
(`FirstTheoremPRoundMean`, `FirstTheoremTRound`) stay in the trial with their disproofs.

**Status of the θ-model, of far atoms above and of necessity in full** (17 December 2026) [proved
in Lean, standard axioms only]. X6, independence of (P3a) for the sum form (6.2): in the new file
`SafeAgents/Power/Axioms/FirstPRoundTheta.lean` (imported by `SafeAgents/Power.lean`), the
θ-model `pRoundThetaPP`, `P = −κ ld S_θ` with `S_θ = (1 − θ/2) ∑ a_h + (θ/2) (∑ √a_h)²`, which is
`∑ a_h + θ ∑_{h<h′} √(a_h a_{h′})` [by hand], `a_h = 2^(−ξ I_h)`; `firstPRoundSum_indep_P3a`: with
(C1a) to (C5a), `IPLogForm`, (I1a) and (I7-S), for `κ, ξ > 0` and `0 < θ < 2` it meets (P1a),
(P2a), (P8-S), (P4a) and (P5-SC) and fails (P3a) and `PPLogSumForm` (which implies (P3a),
`pRoundTheta_axiomP3a_of_logSum`). Departure: every `θ` in `(0, 2)` works, not only small `θ`;
profiles of two humans never reverse an order, so the counter-example to (P3a)
(`pRoundTheta_not_axiomP3a`) uses three, realised by `profileN_ppAt`. W17, far atoms above (the
point left [by hand] in the status of W17): in
`SafeAgents/Power/Axioms/L2b.lean`, the models `M(n, k, j, ε)` (`l2bAboveModel`: `M(n, k + j, ε)`
with `k` goals `{r, a}` and `j` goals `{r, b}`), `l2bAboveModel_wf`, `…_adm`, `…_lpAt`,
`l2bAbove_count` and the counts with an offset `l2bAbove_counts` (`ld(n + 1) − ξ ld(k + 1)`
within `δ` of any `c`); in the trial, `PaperTL2bFormsAbove` (with the paper's `T`, (L2b) excludes
the first and the second form, for every `L`) and `PaperTL2bFormsAll` (all three forms), through
the private `l2bAbovePaperIP`, `…PP`, `…TP` and `…Far`. Departure from the sketch: as the goals
`{r, b}` raise `P(r)`, `X` stays near `τ₀` only if `η P(a)` is near `−ld(1 + 1/γ_r)`, not near 0;
hence the offset in the counts. X10, necessity in full and where the axioms do not select: in the
new file `SafeAgents/Power/Axioms/FirstLNec.lean` (imported by `SafeAgents/Power.lean`),
`firstL_forms_necessity_full`: under (C2a), (C3), `IPLogForm`, (I7-S), `PPLogSumForm` and
`TPThirdForm`, each of the three forms with `λ > 0` meets (L1a), (L2a) with its continuity part,
(L3c), (L4a), (L4-SC) and (L5-S); `firstL_forms_not_selected`: with (C4a) and (C5a) as well, for
each form and each `λ > 0` (and `ρ` of its sign) an `L` meeting these six has that form and
neither of the other two, so without (L-RA) or (L-T4) (`FindingLRAFirst`, `FindingLRASecond`,
`FindingLT4Third`, `FindingLT4Forms`) the disjunction of `firstL_forms` is not narrowed. The
continuity part rests on `E_ℓ g = g(B) − ∫_A^B g′(t) F_ℓ(t) dt` for a smooth monotone `g`
(`firstLNec_integral_cdf`), with `F_ℓ` the distribution function, and the bounds this gives for
a law within `δ` (`NearLaw`, `firstLNec_bounds`). Both theorems take `C`, `I`, `P` and `T` with
the hypotheses as given; no object in the library is shown to meet all of them. The line counts
include the docstrings of ruling 102.

Plan task 3.11, parts (d) and (e), and the gap of X10. In the new library file
`SafeAgents/Power/Axioms/LimitPTL.lean` (imported by `SafeAgents/Power.lean`), on sequences: for
the pairs `ps` of values of `P` along two plays of one length where `P` adds exactly, the defect
of the third form with `λ = 1` (`limitPTLDefect`) is `ld ∑_u γ_r^u` plus the covariance term
`−ld(E[ab] / (E[a] E[b]))`, `a = 2^(−η p_u)`, `b = 2^(−η q_u)`, `E` the mean with the weights
`γ_r^u` (`limitPTL_defect_cov`); for values in `[0, M]` the corrected defect is at most
`2 M² ln 2 (2^M)⁴ η²` for `|η| ≤ 1`, uniformly in `γ_r ≥ 0` and in the plays
(`limitPTL_defect_sq`, `…_isBigO_eta`); the uncorrected defect is `O(γ_r)`
(`limitPTL_defect_gamma`, `…_isBigO_gamma`); `(T + ld ∑_u γ_r^u) / η` tends to the normalised
first form `∑_u γ_r^u x_u / ∑_u γ_r^u` as `η → 0` (`limitPTL_tendsto_mean`); under independent
laws of the trajectories `L = −ld E 2^(−ρT)` adds where `T` adds and inherits a constant defect
`c` of `T` as `ρ c` (`limitPTL_L_inherits`); with two or more counted humans the log-sum is
strictly superadditive (`limitPTL_logSum_superadd`). In the trial `Trial/Power/LimitPTL.lean`,
for the paper's formulas: (d) `P = ξ I` with one counted human, `Δ_P = ξ Δ_I`, and bounds and
limits in `γ_h` carry over (`limitPTL_paperP_one`, `limitPTL_defectP`, `…_carry`); in `B × B`,
`Δ_P = −ξ ld(1 + γ_h^ζ) → −ξ` as `γ_h → 1` (`limitPTL_chainB_defectP`); with two or more counted
humans and `I` adding at the pair, `P(s₁) + P(s₂) < P(s₁, s₂)` (`limitPTL_paperP_several`), and
the example with the goal counts `(1, 2)` and `(2, 1)`, `ξ = 1`, has `Δ_P = 2 ld(3/2)`
(`limitPTL_paperP_static_example`); (e) in the chain `A`, `P = 0` at the four states,
`Δ_T = ld(1 + γ_r)` and `Δ_L = ρ ld(1 + γ_r)` for every `γ_h` (`limitPTL_chainA_pp`,
`limitPTL_chainA_defect`), so (T8a) and (L5a) fail for `γ_r > 0`, `ρ ≠ 0`, and the limit
`γ_h → 1` of `Δ_T` is `ld(1 + γ_r)` (`limitPTL_chainA_not_T8a_L5a`); the bounds above hold for
the paper's `T` where `P` adds at every pair of states of the two plays, the conclusion of parts
(a) and (b) taken as a hypothesis (`limitPTL_paperT_defect`, `…_sq`, `…_gamma`,
`limitPTL_paperT_tendsto`). Not stated in Lean: that (T4) excludes the normalised first form.
The gap of X10: in the trial `Trial/Power/Axioms/FirstLNecPaper.lean`, `firstLNecPaper_hyps`:
`paperC γ_h`, `paperIP γ_h ζ`, `paperPP γ_h ζ ξ` and `paperTP γ_h ζ ξ γ_r η` with
`γ_h, γ_r ∈ (0, 1)` and `ζ, ξ, η > 0` meet every hypothesis of `firstL_forms_not_selected`, so
that theorem is not empty (`firstLNecPaper_nonempty`, `firstLNecPaper_not_selected`). All
proved, with the standard axioms only.

Plan task 3.11, parts (a) to (c). In the new library file `SafeAgents/Power/Axioms/LimitI.lean`
(imported by `SafeAgents/Power.lean`), on the product in which a component that has ended stays
at its last state (`RoundModel.prodStay`, new; `RoundModel.prod` is another reading): its plays
are the padded zips of two independent plays (`RoundModel.prodStay_expect_restLaw`); (b) over an
ordered field, for goals that are sets of terminal states (`RoundModel.GoalsTerminal`) and plays
of the lengths `T_i`, `S(s¹, s²) γ_h^(ζ min(T₁, T₂)) = S(s¹) S(s²)` with `S = ∑_g C^ζ`, `ζ`
natural (`limitICount_prodStay_terminal`); (a) per pair of absorbing goals,
`C¹C² ≤ C(g₁, g₂) ≤ C¹C² + (1 − γ_h) min(H₁, H₂)` and `C(g₁, g₂) γ_h^min(H₁, H₂) ≤ C¹C²`
(`limitICap_prodStay_persistent`); (c) prefix events are absorbing
(`RoundModel.limitI_reaches_absorbing`); at `γ_h = 1` the product's count is at most the product
of the counts, for any goals (`limitICount_prodStay_one_le`); that it is less whenever both trees
have height at least 1 is false as stated (`limitI_swap`: a tree of height 1 with singleton goals
whose believed behaviours avoid their goals has equality), and holds when a goal below the first
start is reached with positive probability and a goal of the second model holds at its start only
(`limitICount_prodStay_one_lt`); with one common height and each goal at one depth only the count is
`∑_k A¹_k A²_k` (`limitICount_prodStay_layers`), with the heights 1 and 2 it is not
(`limitI_chains_unequal`: 3
against 2). In the trial `Trial/Power/LimitI.lean`, for `paperIP`: (a) under (G1) with absorbing
goals `0 ≤ Δ_I ≤ ld(1 + ζ (1 − γ_h) N min(H₁, H₂))` (`limitI_persistent_bound`), `Δ_I = 0` at
`γ_h = 1` and `Δ_I → 0` as `γ_h → 1` from below (`limitI_persistent_limit`), not uniformly: fans
of `k` sure branches with `2^Δ_I ≥ (1 + k γ_h^ζ)/4` (`limitI_fan`); without (G1) the chain
`s → t` with the one goal `{t}` (`limitI_chain_noG1`); the second bound
`0 ≤ Δ_I ≤ ζ min(H₁, H₂) ld(1/γ_h)` (`limitI_persistent_height`); (b) `limitI_terminal_real`; (c)
prefix events (`limitI_prefix_limit`) and, in the chain `s → t` with the goals `{s}` and `{t}`,
`Δ_I = −ld(1 + γ_h^ζ) → −1` (`limitI_chain_singletons`). Hypotheses added: the sums of the
counts positive where the paper has `ld 0 = −∞`; the height read as a bound on the lengths of the
plays. All proved, with the standard axioms only.

## 8. Points for the user

*Answered* (17 December 2026): point 1, ruling 110 (also the readings with a common horizon, as
candidates); point 2, ruling 111 (the sum form first); point 3 under ruling 112 (the disjunction,
and (L-RA), (L-RAw), (L-T4) as candidates beside it, 6.4).

**1. `FindingT8bForms` is false as stated; how should it be repaired?** It claims that (P8a) and
any form of Proposition 5 give (T8b). (P8a) only speaks of models with a common time horizon,
while (T8b) speaks of all terminal states, and an aggregate that is 0 on models with a horizon and
1 on the others breaks it (Section 4.3). Options: (a) add the hypotheses (C2a), (C3w), (I1a) and
(P1a), as `FindingT8aForms` has most of them: then `P` adds at every pair of terminal states
because the capability profile there is that of a static model, where (P8a) applies; (b) replace
(P8a) by the hypothesis that `P` adds at every pair of terminal states; (c) add a common horizon
to (T8b) and (L5b), which changes two axioms (and `PaperTLTerminal`). Recommendation: (a); it
keeps the axioms and the docstring's reasoning, with the missing step supplied.

**2. Level P: which candidate does Lean prove first?** Both candidates of Section 6.2 stand side by
side (ruling 109); they differ by `κ ld n`: for `n` humans of equal power `x` the sum form (the
paper's) gives `κξx − κ ld n`, falling with the number of humans, and the mean form `κξx`. (P4a),
a bystander with very large power changes little, gives the sum; (P1b), copies of the same
population give the same value, gives the mean. Options: (a) the sum form first; (b) the mean
form first; (c) both together. Recommendation: (a): the paper's objects already meet its
necessity half (Sections 3.6, 3.7), and the mean form reuses steps (1) to (5).

**3. Level L: should an axiom select among the three forms of Proposition 6?** The axioms of
Section 6.4 leave `λ E T` (risk-neutral), `λ ld E 2^(−ρT)`, `ρ < 0` (risk-seeking) and
`−λ ld E 2^(−ρT)`, `ρ > 0` (risk-averse; the paper's), as the EMPO paper's Proposition 6 also
does. Options: (a) state the first theorem of L as the disjunction, no new axiom; (b) add an axiom
of risk aversion (a spread of the law that keeps its mean lowers L), which selects the third form;
(c) add an analogue of (T4a) (a branch moved to very large values of T changes L by a bounded
amount), which also selects the third. Recommendation: (a) now; (b) and (c) recorded as
candidates, for a later decision.

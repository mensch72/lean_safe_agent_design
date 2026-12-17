# Phase A: the levels P, T and L on the Round domain

Specification (plan rule 35), by hand, before any proof, of two things: the proofs of the
statements of the levels P, T and L that are still `sorry` or claims (`def … : Prop`) in
`Trial/Power/Axioms/Findings.lean` and `Trial/Power/Axioms/Duration.lean`; and the first theorems
of the three levels on the Round domain. Written 17 December 2026; nothing here is checked by Lean.
Tags: **[by hand]** derived by hand in this note, **[a sketch]** derived by hand with a step not
checked in detail. A statement found false, vacuous or saying something other than its docstring
is reported for review (rule 37), not reworded; every new statement proposed here is for review.
The readings of the first theorems are set side by side as candidates (ruling 109).

Notation: `ld = log₂`; `A`, `B`, `X` the two-state models of `notes/phase-a-ip-findings.md`,
Section 2.1 (`SafeAgents/Power/Axioms/TwoState.lean`); `P′ = counterP γh ζ`,
`f′(x) = 2^(−x) + 4^(−x)`; `I^E = paperIP γh ζ`, `P^E = paperPP γh ζ ξ`, `T^E`, `L^E` the paper's
objects (`Trial/Power/Axioms/Paper.lean`); `κ`, `λ`, `ξ`, `η`, `ρ` positive constants.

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
none [a sketch]. New conflict: (L3b) with the strict part of (L2) (`ConflictL3bRaises`,
Section 5.5) [by hand].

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
for `P^E` gives (I7o) for `I^E` (`ξ > 0`), which `PaperIFails` refutes. Lean: W12.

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
- `FirstTheoremPRoundSum`: the hypotheses of `FirstTheoremPOne`, with (P3a), (P4a) and (P5-SC),
  give `PPLogSumForm`;
- `FirstTheoremPRoundMean`: the hypotheses of `FirstTheoremPOne`, with (P1b), (P3a), (P5-S), and
  (P6a) or (P7a), give `PPLogMeanForm`.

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
and `G_n(S) = H(S/n)`); (6) by (P6a) (`f` strictly concave) or (P7a) (`f` bounded above);
(7) by (P8-S) alone, since `S/n ≤ 1` (the shift (5) needs only (P5-S), or (P5e)).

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
`FirstTheoremIPRound`'s, with these hypotheses; the result is that `T` has the second or the
third form of Proposition 5, and the third under (T4a).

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
(T5b), (T6), (T7a), (T8-S) [by hand], so these axioms leave the second and the third form;
(T4a), with realised extensions by large values (true under `PPLogSumForm`: `P = κξλ_I ld k` at a
terminal state of one human), selects the third (4.4). Without (T8-S): `H(∑_u γ^u 2^(−ηx_u))` with
any continuous strictly decreasing `H`. Whether (T7d) is needed beside (T8-S) is not checked.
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

Where the axioms do not select: each of the three forms satisfies (L1a), (L2a), (L3a), (L3c),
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
reading, "does not raise", keeps the first form too, and stands beside it as (L-RAw)). (L-T4),
the analogue of (T4a): raising the value of `T` on a branch of probability `p < 1` from `y₀` to
`y` raises `L` by an amount bounded in `y ≥ y₀` (one-sided: as `y → −∞` the third form tends to
`−∞`). The first form rises by `λ p (y − y₀)`, the second tends to `∞` with `y`; the third tends
to `−λ ld` of the weighted sum over the other branches, a bounded rise. So (L-T4)
holds for the third form only. The first theorem of L is stated as the disjunction (point 3), and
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

Sizes are estimates. Library unless a declaration names an object of `Trial/Power/Axioms/Paper.lean`
(`paperC`, `paperIP`, `paperPP`, `paperTP`, `paperLP`, `ldSumPP`, `counterP`), which stays in the
trial.

| Step | Declarations | Needs | Lines |
|---|---|---|---|
| W1 | `prodPolicy_isPolicy` | – | 20 |
| W2 | `restLaw_congr` (equal step laws), `addHuman_restLaw` (bystander) | – | 70 |
| W3 | `isPlay_of_restLaw_pos`; `ReadingRelationsTFirst` (to the library) | – | 70 |
| W4 | two-state laws under `joint`, plays, `valueLaw` of a point mass | W1 | 90 |
| W5 | `FindingP5aEmpty`, `FindingT7cEmpty`, `FindingL4bEmpty` (to the library) | – | 80 |
| W6 | `ConflictP8Coverage`, `ConflictP8CoverageArch` (core facts factored) | W1 | 180 |
| W7 | `discSum` lemmas; the five findings of 4.1, 4.2, 4.4, 4.5 (to the library) | W1, W4 | 280 |
| W8 | `Duration.FindingTicks` (to the library) | – | 60 |
| W9 | `staticCountsModel` with `_wf`, `_isStatic`, `_goalCount` | – | 80 |
| W10 | `ldSumPP` lemmas of 3.3, `paperIP_addHuman` (trial) | W2 | 220 |
| W11 | `FindingPPExpCounter`, `FindingP5eExcludesCounter` (trial) | W5, W9, W10 | 150 |
| W12 | `PaperPSatisfies`, `PaperPFails` (trial) | W9, W10 | 90 |
| W13 | `paperIP_prodStatic`, `PaperPCorrected` (trial) | – | 110 |
| W14 | values at terminal states (5.1); `PaperTLFail`, `PaperTLTerminal` (trial) | W1, W4 | 160 |
| W15 | `prodStatic_restLaw` (library); `PaperTLCorrected` (trial) | W13 | 170 |
| W16 | `M(q)`, `ConflictL3bRaises` (library); `PaperL3bFails` as a theorem (trial) | – | 200 |
| W17 | `M(n, k, ε)`, limits; `PaperL2bFails` as a theorem (trial; optional) | W1 | 400 |
| W18 | `FindingT8bForms` as decided (point 1; library) | W1 | 150 |
| X1 | shift lemma (`Steps.lean`) | F3 | 80 |
| X2 | translation step (`Steps.lean`) | F3 | 200 |
| X3 | `addHuman_wf` proved (its trial statement), to the library | – | 120 |
| X4 | `n`-human profile model | X3 | 280 |
| X5 | `FirstTheoremPOne` and proof | X1, W9 | 150 |
| X6 | the two forms and the two candidates of 6.2 | X2, X4, X5 | 600 |
| X7 | chain model with side goals | X4 | 300 |
| X8 | `FirstTheoremTRound` | X1, X2, X6, X7 | 600 |
| X9 | lottery model | X7 | 300 |
| X10 | `FirstTheoremLRound` | X1, X8, X9 | 450 |

Order. Independent, in parallel: W1, W2, W3, W5, W8, W9, W13, X1, X2, X3. Then W4, W6, W10; then
W7, W11, W12, W14, W15, W16; W18 after point 1. The first theorems: X5 after X1; X4 after X3;
X6, X7, X8, X9, X10 in that order. W17 is optional. New theorems and forms (`ConflictL3bRaises`,
the repaired `FindingT8bForms`, the first theorems and their forms, the two claims made theorems)
wait for their review (rule 37); helper lemmas and the proofs of the existing statements do
not.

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

# Phase A: the first theorems on the SemiMarkov domain, and step (g)

Specification (plan rule 35), by hand, before any proof, of two things: the first theorems of the
levels C, I, P, T and L on the SemiMarkov domain (rulings 82 and 85), and step (g) of plan task 3.8,
the bridge G0 and the steps G1 to G6 of `notes/power-axiomatics.md`, Section 3. Written 17 December
2026, before the Lean proofs; the tags of Sections 2 to 5 are those of that day. Since then Lean has
decided most of the statements: the table of Section 1 gives the status of each, and the status
paragraphs of Section 6 stand in the order in which they were written; where two differ, the later
one holds. The first theorems of the levels I to L take Q1 for sequences as a hypothesis
(`QuasiArithRepSeq`; proved since 25 December, `quasiArithRepSeq_holds`, as are Q1 for lotteries, Q2
and Q3, so nothing is assumed). Tags: **[by hand]** derived by hand in this note, **[a sketch]**
derived by hand with a step not checked in detail, **[open]** not derived. No statement in the
repository is reworded here (rule 37); every new statement is proposed for review, and readings
stand side by side as candidates (ruling 109).

Notation: `ld = log₂`; `a, γ ∈ (0, 1)` discount factors; `τ_g` the hitting time of the goal `g`;
`[d] = (1 − γ^d)/(1 − γ)` the time weight of a duration `d` (`[1] = 1`, `[0] = 0`); `ψ_q` the map of
capabilities across one step aimed at with probability `q`; `κ, λ, ξ, η` positive constants. "Round
forms" are `GACForm` and `IPLogForm` (`SafeAgents/Power/Axioms/FirstTheorems.lean`).

## 1. Results in brief

| Statement | Status | Section | Step |
|---|---|---|---|
| `SMFirstTheoremGAC` (S4), existing claim | holds emptily, since no object meets its hypotheses (`smFirstTheoremGAC`); with the steps read at the end of the event, `SMFirstTheoremGACEnd`, proved (`smFirstTheoremGACEnd`, wave 10) | 3.2 | Y4 |
| `SMFirstTheoremIPSep` (new): separable, without (I7-S) | false given Q1 for sequences (wave 11); repair with (C01) proved (wave 11) | 3.3 | Y6 |
| `SMFirstTheoremIP` (new): log form, (I5a) as printed | false given Q1 for sequences (wave 11); repair with (C01) proved (wave 11), by static race products | 3.3 | Y6 |
| `FindingI6aPowerSM`, `FindingI6dPowerSM` (existing) | false (wave 11; I6a outright since round 7, the scaled profiles realised); repairs with `f` increasing proved (wave 11), on the restatements eight of nine, the ninth, `FindingI6aPowerWCCDtEndMono`, in wave 12; the hypotheses of the six repairs on (I6a) are met (`exists_tick_hypotheses`, `exists_sm_hypotheses`, `SafeAgents/Power/Axioms/I6aMonoWitness.lean`, wave 12) | 3.3 | Y6 |
| `SMFirstTheoremPOne` (new), one counted human, and its (C01) variant | proved (wave 11), (C01) not used | 3.4 | Y7 |
| `SMFirstTheoremPSum` (new), weighted variant beside it | `SMFirstTheoremPSum`, `…PWeightedScale` and their (C01) and WF variants proved (wave 11), (C01) not used; the hypotheses of the first two are met (`exists_axiomsPSum`, `exists_axiomsPWScale`), of the (C01) variants too (`SMPSumC01.exists_axiomsPSumC01`, `…PWScaleC01`); `SMFirstTheoremPWeighted` false given Q1 for sequences (wave 11) | 3.4 | Y7 |
| `SMFirstTheoremPMean` (new; false on the Round domain), `…PMeanNonneg`, (C01) variants | proved (wave 11), (C01) not used; the hypotheses of each are met (`exists_axiomsPMean`, `SMPMeanC01.exists_axiomsPMeanC01`) | 3.4 | Y7 |
| `SMFirstTheoremTEvSC` (new): time weight `[d]` | proved (wave 11), via the fresh realisation per event `SMEvRealisationFresh`; the realisation at every start state `SMEvRealisationClaim` false given Q1 for sequences (`not_smEvRealisationClaim`, wave 11) | 3.5 | Y9 |
| `SMFirstTheoremTEv` (new), without (T8-SC-Ev) | proved (wave 11), the same proof as the claim above; (T8-SC-Ev) not used | 3.5 | Y9 |
| T under the instant reading | the readings `AxiomT1Inst` to `AxiomT7Inst` (wave 10); the agreement on step paths `SMInstStepAgreement` proved, with the end weight 1 false (wave 11); the link to plays false with the constancy only, proved with P at the end state (`SMInstPathStepEndClaim`, wave 11; every age is exposed); the first theorem on step plays proved with both end weights (`smFirstTheoremTStepEnd`, `smFirstTheoremTStep`), but under its axioms every step play has the duration 0 (wave 12); under the instant readings [open] | 3.6 | Y11 |
| `SMFirstTheoremLEv` and its five variants (new) | proved (wave 11), via the abstract core `LCore.forms_pos` and the gadget `SMLGadget.realise`; (L4-SC) and (T8-SC) not used; the hypotheses of all six met together (`exists_axiomsLEvAll`) | 3.7 | Y10 |
| G0: form of the count, `V_θ`; N2 under (CN6) | proved (wave 11) | 4.3 | J5 |
| G0: REC holds for the Round forms iff `φ ∝ (f − f(0))^ζ` on `[0, γ_C]` and `f ∘ F` is affine on `[f(0), f(γ_C)]`, `γ_C = F(f(1))` | proved (wave 11) | 4.4 | J6 |
| G0: additivity of I over products of trees | **fails**, proved (wave 11) | 4.6 | J7 |
| G1: N2 on acyclic graphs, compatibility read as (CN1) on 𝒟₁ | proved (wave 11) | 5.1 | J8 |
| G1 (B4): REC forces every chance event into the sequence, `ζ ≠ 1` | proved for the count of goals as states (wave 11) | 5.1 | J8 |
| G2: N2-w from the invariance under splitting | proved (wave 11), the shape of (W2) assumed; without it false (count axioms on triples), with compatibility at every mass proved (wave 11) | 5.2 | J9 |
| G3: the split of a wait gives D-t; D-t is N2 at unit durations | proved on the rule (wave 11) and, with the shape as a premise, on models (wave 12, trial) | 5.3 | J10 |
| G3: D-t and the SemiMarkov sum form with singleton goals differ | proved for the note's per-state count, on the rule (wave 11) and on models (wave 12, trial: `dtCount_ne_perStateCount`) | 5.3 | J10 |
| G5: a random wait on the rule of a state: the event rule and the capability rule, each characterised; both kernels only at `ζ = 1` | proved on the rule (wave 12, trial); models and several robots [open] | 5.5 | – |
| G6: the weight of an action by volume, `1 − θζ` its exponent; `θ = 1` gives the kernel `(v p / p₀)^(1 − ζ) q^ζ` | proved on the kernel (wave 12, trial); models [open] | 5.6 | – |
| G4: partial observability; events of different kinds in one model | proved (wave 12, trial): world states or observed states as waypoints, each selected by an axiom; durations with observed states [open] | 5.4, 5.4a | – |

## 2. Shared tools

**2.1 Steps that carry over verbatim.** The value-level steps of the Round proofs take numbers,
multisets and functions, not models: F1 to F3 (`halfLine_affine`), the translation step X2, the
lottery representation, the uniqueness step of the convexity, the steps P6 to P9 of
`firstTheoremIP7S`, `pRound_logSum`, the forms of `firstTheoremTRoundSC` and of
`firstTheoremLRound`. They are applied on the SemiMarkov domain unchanged. Two Round steps are not
needed: the gap lemmas (`lotteryRep_gap`), since the realised capabilities fill `[0, 1]` (M6),
and the restriction of the shift lemma X1 to powers at least 0; the latter is needed on the whole
line, since realised individual powers fill ℝ under weak coverage (3.4).

**2.2 Lemma M (multiplicative equation on an interval)** [by hand]. Let `H` be continuous and
strictly increasing on `[0, b]`, `H 0 = 0`, `b > 0`, and `H(qt) H(b) = H(qb) H(t)` for `q ∈ [0, 1]`,
`t ∈ [0, b]`. Then `H(t) = H(b) (t/b)^ζ` for some `ζ > 0`. Proof: `G(x) = ln(H(b e^(−x))/H(b))`
on `x ≥ 0` is continuous, `G(0) = 0`, and `G(x + y) = G(x) + G(y)` for `x, y ≥ 0`; so
`G(x) = −ζ x`, with `ζ > 0` by monotonicity.

**2.3 Lemma D (the merge of a wait)** [by hand]. Let `w(d + d′) = w(d) + γ^d w(d′)` for
`d, d′ ≥ 0`, `γ ∈ (0, 1)`. Then `w(d) = w(1) [d]`. Proof: exchanging `d` and `d′` gives
`w(d)(1 − γ^(d′)) = w(d′)(1 − γ^d)`, so `w(d)/(1 − γ^d)` is constant for `d > 0`; `w(0) = 0`
from `d = d′ = 0`. No regularity is needed. Likewise `δ(d + d′) = δ(d) δ(d′)` with `δ` monotone
and positive gives `δ(d) = δ(1)^d`.

**2.4 Realisation gadgets on the SemiMarkov domain.** The Round realisation models (two-state,
`staticCountsModel`, ProfileN, Chain, Lottery, `absorbModel`) are members of the domain
(`IsRound.toSemiMarkov`) but give only the Round values, with the gap. The SemiMarkov proofs need
models rebuilt as `SemiMarkovModel`s with: (i) a chance event of duration 0 (a lottery over
continuations, so capabilities fill `[0, 1]`); (ii) a sure wait of any duration `d`; (iii) the
commutation models A and B (a wait of `d₁` then `d₂` against `d₂` then `d₁`); (iv) start states
outside every goal (weak coverage), so a profile need not contain a 1. Step Y2.

## 3. The SemiMarkov domain

### 3.1 What carries over

Decision 16 (a): a characterisation carries over in neither direction, so each first theorem is
restated on the SemiMarkov situations (`TimedSit`, objects of the general layer) with its own
proof. Round ⊂ SemiMarkov for every member; Round ⊂ Tick only with a time function; the copying
by round count (ruling 84, `AxiomRoundCopy`) carries statements of the Tick domain about objects
of the general layer to Round members, not statements about the Round objects, and is not used
below. A SemiMarkov theorem restricted to Tick models keeps its sufficiency half only; the Tick
statements stay separate (with the steps read at the end of the event, `TickFirstTheoremGACPowEnd`
fails, with a log-periodic `f`: `not_tickFirstTheoremGACPowEnd`; `TickFirstTheoremGACPow` as stated
holds emptily; `notes/phase-a-level-c-selection.md`).

| Round statement | On the SemiMarkov domain | Why |
|---|---|---|
| `FirstTheoremGAC` (`F` free) | restated: (S4), `F` fixed by `f`, `a` | all waits commute |
| `FirstTheoremIP4SRound`, `…IP7S`, `…IPRound` | restated: `SMFirstTheoremIPSep`, `…IP` | no gap |
| part 2 of `FirstTheoremIP4S` (convexity) | as printed, on `[0, 1]` | no gap |
| `FirstTheoremIP34E` | (S5), `FindingI6dPowerSM` | sure waits fill `(0, 1]` |
| `FirstTheoremIPZ` (general layer) | holds emptily there too; use `…IPZRel` [open in Lean] | as now |
| `FirstTheoremPOne`, `…PRoundSum`, `…MeanNonneg` | restated; proofs carry | value-level steps |
| `FirstTheoremPRoundMean` (false) | restated; proved (`smFirstTheoremPMean`) | (P7a) gains content |
| `FirstTheoremTRoundSC` | restated per event, `[d]` weights | durations |
| `FirstTheoremTRound` (false) | restated; proved (`smFirstTheoremTEv`) | X8 does not extend |
| the six `FirstTheoremLRound…` | restated per event; proofs carry | value-level steps |

Each restated theorem keeps the Round theorem beside it (ruling 82 (c)): the results are stated
on both domains. A restriction map from the general layer to the Round objects
(`GACObject.onRound`, `IPObject.onRound`, …, through `RoundModel.toWorld`) lets a SemiMarkov form,
restricted to Round images, be compared with the Round form; built in step Y1
(`SafeAgents/Power/Axioms/OnRound.lean`).

### 3.2 Level C: `SMFirstTheoremGAC` (S4)

**Statement** (existing claim, `Trial/Power/SemiMarkovReadings.lean`): under Q1 for lotteries and
Q3, (C1c), (C2a), (C3-t), (C4-t) and (C5a) give `SMGACForm`: `f(C) = E a^τ` with `f` continuous,
strictly increasing, `f 0 = 0`, `f 1 = 1`, `a ∈ (0, 1)`.

**Proof** [a sketch]. (1) A chance event of duration 0 with branches of capabilities `x_i`: by
(C1c) the capability is a function of the hitting-time law, which is the mixture; with (C5a) and
the values filling `[0, 1]`, Q1 for lotteries gives `f(C) = Σ p_i f(x_i)` with `f` unique up to
an affine map, fixed by `f 0 = 0` ((C2a)) and `f 1 = 1`. (2) A sure wait of duration `d` maps
`x` to `ψ_d(x)`; the commutation models A and B with (C1c) give that `f ∘ ψ_d ∘ f⁻¹` commutes
with every mixture with 0, so it is linear: `f(ψ_d(x)) = a_d f(x)`, with `a_d < 1` by (C3-t).
(3) Sure waits of `d₁` then `d₂` are one of `d₁ + d₂` ((C1c)), so `a_{d₁+d₂} = a_{d₁} a_{d₂}`;
Q3 after `x ↦ ln` gives `a_d = a^d`. (4) Induction on the number of events before the hitting
time, a random first duration being a chance event of duration 0 followed by sure waits. The
selection of `f` (identity or a power) is the subject of `notes/phase-a-level-c-selection.md`.

**Status (17 December 2026, wave 9).** The hypotheses (C1c), (C2a) and (C5a) are met by no object on
the timed part (`not_axiomsC1cC2aC5aSM`; `notes/phase-a-level-c-selection.md`), so
`SMFirstTheoremGAC` holds emptily. The sketch above is meant for the second reading of the next
start state added in wave 9 (`DECISIONS.md`). Step Y4 proved the statement restated with it,
`SMFirstTheoremGACEnd` (`smFirstTheoremGACEnd`, `SafeAgents/Power/Axioms/SMFirstGAC.lean`, wave 10),
whose hypotheses some object meets (`exists_axiomsC1cC2aC3tC4tC5aEnd_SM`).

### 3.3 Level I

**Readings.** Present: (I1a), (I2a), (I4b), (I5a), (I6a), (I6n), (I6d), (I7-Z)
(`AxiomI1aSM` to `AxiomI7ZSM`). Added in wave 10:
`AxiomI3aSM` (the cardinal reading of (I3) on the timed part, as (I3a) on the Round domain) and
`AxiomI7SSM` (composition with a static component whose goals are all terminal: counted humans,
timed, `ParAdm`, the second component static). The general-layer `AxiomI7SGen` allows any mover
and so makes `FirstTheoremIPZ` hold emptily (`notes/phase-a-gac-ip.md`, Section 7); the
SemiMarkov reading restricts to counted humans to avoid that.

**`SMFirstTheoremIPSep`** (new). In words: under Q1 for sequences, for every `C` and `I` over ℝ, the
level-C hypotheses of (S4), and (I1a), (I2a), (I3a) and (I4b) on the timed part give
`SMIPSumForm C I f F` for some `f`, `F` (continuous, strictly increasing, `f 0 = 0`). Proof [a
sketch]: the profiles realised with `n` goals fill `[0, 1]^n` (gadget (i)), a connected product, so
Q1 for sequences applies at each size; entries 0 ((I4b)) and a uniqueness lemma for additive
generators glue the sizes. On the Round domain the profiles of a size are `{1} × V₀ⁿ` with `V₀` not
connected, and the lexicographic model (`FindingIPLexCounter`) refutes the separable form without
(I7-S); on the SemiMarkov domain that model fails the continuity of (I2a), since an entry can
approach 1 from below. A result that differs between the domains (ruling 82 (c)). Corrected in wave
11: the Lean readings (`SMIPAt`) range over every admissible situation, and the level-C axioms bind
`C` on the timed part only, so the claim is false, given Q1 for sequences
(`not_smFirstTheoremIPSep`); the sketch holds for the repair with (C01), `SMFirstTheoremIPSepC01`,
proved (`smFirstTheoremIPSepC01`).

**`SMFirstTheoremIP`** (new). As above, with (I7-S-SM): `I = λ ld Σ φ(C)` with `φ` continuous,
strictly increasing, `φ 0 = 0`, `φ 1 = 1`; with (I5a), `φ` strictly convex on `[0, 1]` (the printed
form; on the Round domain only on the realised `[0, c]`). Proof [a sketch]: the steps P6 to P9 of
`firstTheoremIP7S` on profiles that need not contain a 1. Corrected in wave 11: false for the same
reason (`not_smFirstTheoremIP`); the repair is `SMFirstTheoremIPC01`, proved
(`smFirstTheoremIPC01`).

**`FindingI6aPowerSM`, `FindingI6dPowerSM`** (existing, with Q1 and Q3 as now): sure waits of every
duration scale the capabilities by `a^d`, which fills `(0, 1]` (step (2) of 3.2); the scaling
theorem (F2, F3) gives `φ = α x^ζ` on `[0, 1]` [a sketch]. The (CD-t) restatements of
`Trial/Power/LevelCSelection.lean` hold emptily (`findingI6aPowerSMCDt`, `findingI6dPowerSMCDt`);
those with the steps read at the end of the event were to follow from these and
`SMFirstTheoremGACPowEnd`. Corrected in wave 11: `SMIPSumForm` does not ask `f` increasing, so both
fail (`not_findingI6aPowerSM`, `not_findingI6dPowerSM`), and so do the restatements read at the end
of the event; the repairs ask `f` strictly increasing on `[0, 1]` and are proved
(`findingI6aPowerSMMono`, `findingI6dPowerSMMono`; Section 6).

### 3.4 Level P

**Readings.** Present: (P5a), (P8-Z) (`AxiomP5aSM`, `AxiomP8ZSM`). Added in wave 10
(`SafeAgents/Power/Axioms/SMLevels.lean`): (P1a), (P2a), (P4a), (P5-SC), (P8-S), (P1b), (P3a),
(P6a), (P7a) on the timed part with unit weights.

**Unit weights.** `SMFirstTheoremPOne`, `SMFirstTheoremPSum`, `SMFirstTheoremPMeanNonneg` (new):
the hypotheses of the Round theorems read on the timed part with unit weights (`SMPPAt`),
conclusions `P = κ I` (one human), `SMPPLogSumForm` (`−κ ld Σ_h 2^(−ξ I_h)`) and the mean form; all
proved since. Proofs carry [a sketch]: `pRound_logSum` and the shift lemma, the latter on the whole
line, since under weak coverage `I = λ ld Σ φ(C)` takes every real value (profiles `{y}`,
`y ∈ (0, 1]`, give `(−∞, 0]`).

**`SMFirstTheoremPMean`** (new; the restatement of `FirstTheoremPRoundMean`, false on the Round
domain). Proved since (`smFirstTheoremPMean`). The sketch: on the Round domain (P7a) holds emptily
because its witness `x₁` may be negative while every realised power is at least 0
(`pRound_axiomP7a`); on the SemiMarkov domain negative powers are realised, so (P7a) as printed has
the content of (P7a-realised) and excludes the arithmetic-mean counter-model (`x₃` large raises the
mean); the proof of `firstTheoremPRoundMeanNonneg` then applies. The profiles `(x₁, x₃, r)` are
realised together by the gadget with several humans (`SMMulti.realise_sit`). A result that differs
between the domains, so it is stated on both (ruling 82 (c)).

**Positive weights** (ruling 85 (b)): `SMFirstTheoremPWeighted` (new) with (Split)
(`SafeAgents/Power/Axioms/Weighted.lean`) beside the sum form: `P = −κ ld Σ_h w_h 2^(−ξ I_h)` [a
sketch]: (Split) makes a player of weight `w₁ + w₂` two players of weights `w₁`, `w₂` with its
power, so the weighted sum is the unit-weight sum on rational weights, then by continuity.
Corrected: (Split) relates only profiles of the same total weight, so this fails [by hand]; refuted
up to (P4a) in wave 11 (Section 6), then, given Q1 for sequences, once plain (P4a) was proved for
the aggregate (`not_smFirstTheoremPWeighted`); the repair `SMFirstTheoremPWeightedScale`, which adds
the scaling of the weights (`AxiomPWScaleSM`), is proved.

### 3.5 Level T, per event

**Readings.** Present: (T1-w), (T0-w), the merge, (T8-w) per event (`AxiomT1wEv`, `AxiomT0wEv`,
`AxiomTMergeEv`, `AxiomT8wEv`). Added in wave 10 (`SafeAgents/Power/Axioms/SMLevelsT.lean`):
`AxiomT2wEv` to `AxiomT7wEv` (the readings of (T2) to (T7) on event pairs), `AxiomT8SCEv` (static
composition) and `AxiomT4aEv`; at level L, (L1a) to (L4a), (L4-SC), (L5-S), (L-RA) and (L-T4) per
event.

**`SMFirstTheoremTEvSC`** (new). In words: under Q1 and Q3, with the hypotheses of
`SMFirstTheoremPSum` and (T1-w) to (T8-SC-Ev) per event, `T` of a play with event pairs
`(P_k, d_k)` at times `t_k` is of the second or third form of Proposition 5 with the weights
`γ^(t_k − t_0) [d_k]`; the third form, `−λ ld Σ_k γ^(t_k − t_0) [d_k] 2^(−η P_k)`, under (T4a-Ev).
Proof: the forms of `firstTheoremTRoundSC` give a weighted quasi-arithmetic sum with a weight
`A(t) w(d)` per event [a sketch]; stationarity gives `A(t) = γ^t` (Lemma D, multiplicative part);
the merge gives `w(d + d′) = w(d) + γ^d w(d′)`, so `w(d) = [d]` by Lemma D with `w(1) = 1`
[by hand], and (T0-w) agrees (`[0] = 0`). On unit durations the weights are the Round weights.

**`SMFirstTheoremTEv`** (new, without (T8-SC-Ev)): first expected to **fail** as on the Round domain
[a sketch]: the counter-model X8 of `FirstTheoremTRound` is a Round model; it was to be extended to
an object on all SemiMarkov situations that meets the per-event readings, which the merge allows.
Corrected in wave 11: X8 does not extend (`not_shift_firstTKink`) and the claim is proved
(`smFirstTheoremTEv`; Section 6); (T8-SC-Ev) is not used.

### 3.6 Level T, instant reading

[disproved] is the first theorem from the instant readings (`not_SMFirstTheoremTInst`,
`not_SMFirstTheoremTInstEnd`; under their axioms only plays of the duration 0 have an instant path,
and there T stays free where P is negative; last status of Section 6); the readings are
`AxiomT1Inst` to `AxiomT7Inst` (wave 10), beside `AxiomR0SplitInst`. On a step path (the state
constant between events) the instant sum `∫ γ^t 2^(−η P(x_t)) dt` is `(1 − γ)/ln(1/γ)` times the
per-event sum with the weights `[d_k]`, except at the terminal state, which counts one unit per
event and `1/(1 − γ)` units in the integral (proved: `smInstStepAgreement`); so the two readings
agree on step paths up to the normalisation and the terminal weight. Inside a wait `P` changes with
the age (`FindingSplitConflictSM`), so the step paths are not all paths; the histories do not
record durations, so T reads the laws of the durations through the clock of the situation.
Proposed: state the instant readings first, derive the form on step paths, extend by continuity in
the paths.

### 3.7 Level L

`SMFirstTheoremLEv`, `…RA`, `…T4`, `…SC`, `…SCRA`, `…SCT4` (new): the six Round theorems with T
read per event, (T4a) per event among the hypotheses, and (L1a) to (L4-SC) and (L5-S) per event
(`AxiomL5SEv`; not the race reading `AxiomL5wEv`). All six are proved (`smFirstTheoremLEv` and the
others; Section 6). The forms of Proposition 6 (`λ E T`, `λ ld E 2^(−ρT)` with `ρ < 0`,
`−λ ld E 2^(−ρT)` with `ρ > 0`) carry [a sketch]: the proofs (`firstL_forms`, `firstLT_third`) use
lotteries over plays, which gadget (i) gives with durations 0. Variants on the instant reading after
3.6.

## 4. Step (g): the bridge G0

### 4.1 The domain 𝒟₀

Round models that are tree-shaped (in Lean, every state has at most one predecessor:
`UniqueParent`, `SafeAgents/Power/Axioms/CountTree.lean`; a model may hold several trees), with
the goals of each human the singletons of all states (`Γ = St`, `target g s ↔ s = g`), and
Assumption T: under the aim at `{g}`, the probability of moving from `s` to the child `c` on the
path to `g` depends only on `c` (not on `g`); call it `q_h(s, c)`. The believed behaviour need
not be rational, so every family `q ∈ [0, 1]` in which an only child has `q = 1` is realised (a
child with `q = 0` is a sink).

### 4.2 Profiles on 𝒟₀

With the Round forms, `C(s, g) = 1` if `g = s`, `0` off the subtree of `s`, and
`C(s, g) = ψ_{q_c}(C(c, g))` for `g` below the child `c`, where
`ψ_q(x) = F(f(0) + q(f(x) − f(0)))` [by hand]. So the profile at `s` is
`{1} ⊎ ⨄_c ψ_{q_c}(profile at c)` plus zeros, and the realised entries below 1 fill `[0, γ_C]`,
`γ_C = F(f(1)) < 1` (depth 1 with any `q`). Every profile has exactly one entry 1.

### 4.3 The count and its axioms

The count is an abstract object `V` (`RoundCountObject`, a function of model, policy, human and
state), with `I = λ ld V` as its definition up to the scale. Its axioms on 𝒟₀ restate those of
the levels C and I there:

| Code | Axiom on 𝒟₀ | Source |
|---|---|---|
| (CN0) | `V = 1` at a state with no successor | (C2a), (I4a): only `{s}` counts |
| (CN1) | REC: `V(s)` is a function of the multiset of pairs `(q_c, V(c))` | new |
| (CN2) | `V(s) − 1` is additive over disjoint sets of children | (I3a), cardinal |
| (CN3) | a child with `q = 0` changes nothing | (C2a), (I4a) |
| (CN4) | continuous; strictly increasing in each `q_c` and `V(c)` | (C5a), (I2a) |
| (CN5) | `V(s)` depends only on the multiset of (depth, probability) of the goals | (C1c), (I1a) |
| (CN6) | homogeneity: the term of a child is proportional to `V(c)` | new |

**Theorem (form of the count)** (proved: `firstTheoremCountTree`, with (CN6)
`firstTheoremCountTreeN2`). On 𝒟₀, (CN0) to (CN5) give `a ∈ (0, ∞)`, `ζ > 0`,
`θ > 0` with `V_θ = 1 + θ (Ñ − 1)`, `Ñ(s) = Σ_g (a^(k_g) p_g)^ζ` (`k_g` the depth, `p_g` the
product of the `q` on the path); with (CN6), `θ = 1`, and `V = Ñ` is N2:
`V(s) = 1 + a^ζ Σ_c q_c^ζ V(c)`. With (C3) strict, `a < 1` [by hand].

Proof. (CN1) to (CN3): `V(s) = 1 + Σ_c G(q_c, V(c))`, `G(0, ·) = 0`. Moving all grandchildren of
one child to a sibling with the same `q` keeps the multiset of (CN5), so
`G(q, 1 + u) + G(q, 1 + v) = G(q, 1 + u + v) + G(q, 1)`, and with (CN4)
`G(q, v) = μ(q) + κ(q)(v − 1)`. Two children `c₁`, `c₂` with one leaf child each: exchanging the
leaves so that the products `q₁ r₁` and `q₂ r₂` stay with their depth, and taking `r₂ = 0`, gives
`κ(q) μ(p/q) = κ(1) μ(p)` for `p ≤ q`; Lemma M gives `μ(x) = μ(1) x^ζ`, `κ(q) = κ(1) q^ζ`.
Unrolling, a goal at depth `k` counts `μ(1) κ(1)^(k−1) p^ζ`; set `a^ζ = κ(1)` and
`θ = μ(1)/κ(1)`. (CN6) is `μ(q) = κ(q)`, i.e. `θ = 1`. Conversely N2 meets (CN0) to (CN6).

### 4.4 Compatibility with the Round forms

**Theorem** (the equivalence is proved: `countCompatRound`). On 𝒟₀ let `C` have `GACForm` with
`(f, F)` and `I` have `IPLogForm` with `(λ, φ)`, and `V = 2^(I/λ) = Σ_g φ(C(s, g))`. Then `V` meets
(CN1) iff there are `ζ > 0`,
`α ∈ (0, 1)`, `c′ > 0` with `φ = c′ (f − f(0))^ζ` on `[0, γ_C]` and
`f(F(f(0) + t)) = f(0) + α t` for `t ∈ [0, f(γ_C) − f(0)]`. Then
`V(s) = 1 + Σ_c (μ(q_c) + (α q_c)^ζ (V(c) − 1))` with `μ(q) = φ(ψ_q(1))`, and `V` is N2 with
`a = α` iff also `μ(q) = (α q)^ζ` on `[0, 1]`. The EMPO paper's `C` and `I` (`f = id`,
`F = γ_h ·`, `φ = x^ζ`) give N2 with `a = γ_h` [by hand].

Proof. (CN1) asks `Σ_i φ(ψ_q(x_i))` to be a function of `q` and `Σ_i φ(x_i)` over the entries
of a child's profile; the entries below 1 fill `[0, γ_C]` and zeros may be added, so
`φ ∘ ψ_q ∘ φ⁻¹` is additive, hence linear, on `[0, φ(γ_C)]`. With `H = φ ∘ F(f(0) + ·)`,
`t = f(x) − f(0)` and `b = f(γ_C) − f(0)`, this is `H(q t) = κ(q) φ(x)` for `t ∈ [0, b]`. At
`q = 1`, `H = κ(1) φ ∘ (f − f(0))⁻¹`, so `H(qt) H(b) = H(qb) H(t)`; Lemma M gives
`H(t) = c t^ζ`, hence the two identities, with `α^ζ = c/c′`; `α < 1` since `F(f(0) + ·)` maps
`[0, f(1) − f(0)]` onto `[0, γ_C]` and `b < f(1) − f(0)`. The entries below 1 stay in the linear
range, so only the last step into a goal, `μ`, is free, above `q = b/(f(1) − f(0))`. Conversely
the identities give (CN1).

**Consequences** ((a) and (b) proved: `countCompatRound`, `countCompatCN5`, `countCompatTheta`).
(a) The compatibility fixes `φ` as a power of `f − f(0)` on the realised range,
from REC alone, without (I6). With (CN5) as well, `μ` is a power too and `V = V_θ`. (b) Below
that bound `μ(q) = c′ (α (f(1) − f(0)) q)^ζ`, so `θ = c′ (f(1) − f(0))^ζ`, and `θ = 1` iff
`φ(1) = 1` continues the power: the gap leaves `θ` free on the Round domain. For the count read
from the level I on the SemiMarkov domain (5.3, second reading), an event of duration 0 with
`q = 1` gives the next state the capability 1 ((C1c)), so `θ = 1` there [a sketch]. (c) The
compatibility axiom of G0 is (CN1) with `I = λ ld V`; no axiom of the levels C and I is
replaced.

### 4.5 Independence

`V_θ` with `θ ≠ 1` meets (CN0) to (CN5) and fails (CN6) (`countThetaFailsCN6`).
`V = 1 + Σ_g a^(k_g)(p_g + p_g²)/2` fails
(CN1) (the term of a child is not a function of `(q, V(c))`) and meets (CN0), (CN2), (CN3), (CN5)
and continuity. `G(q, v) = q² + q(v − 1)` meets (CN0) to (CN4) and fails (CN5) (`countSquareIndep`).
The others are needed for the shape of the recursion (no counter-model written). Corrected in wave
11: in the
readings on realised multisets (CN0) and (CN2) give (CN1) (`axiomCN1_of_CN2`), so the second example
cannot meet (CN2) there (`not_countMixIndepNote`); it meets (CN0), (CN5) and (CN2) read on the
children of one model (`AxiomCN2Cut`), and fails (CN1) (`countMixIndepCut`). With (CN3) and the
continuity of (CN4) read on one model too (`AxiomCN3Cut`, `AxiomCN4ContTree`), it meets them as well
(`countMixIndepOne`; the strict part of (CN4) is not among the claims).

### 4.6 What fails on 𝒟₀

Additivity of `I` over products: the product of two chains `s → t` with `q = 1` is a chain of
one step, `V = 1 + a^ζ`, while `V₁ V₂ = (1 + a^ζ)²`; so `I` of the product falls short of the sum
by `λ ld(1 + a^ζ)` (proved: `countProdShort`; plan task 3.11 (c)). The goals of a product of 𝒟₀
models are the
singletons of the product, not products of goals, so (I7-S) and the product axioms are not
statements on 𝒟₀; the outer function is fixed by `I = λ ld V`, not by (I7-S).

## 5. Steps G1 to G6

Each step states its domain, its compatibility axiom (on the previous domain the new count is the
previous one) and its expected result. No axiom of a previous step is replaced; an axiom that
fails on the new domain is reported (rule 37).

| Step | Domain | Compatibility axiom | Expected result |
|---|---|---|---|
| G1 | acyclic graphs, trajectory goals = paths | count of the unfolding | N2 on graphs, proved |
| G2 | weights on states, `w = Ψ/p₀` | splitting into micro-states | N2-w, proved with the shape as a premise, or without it with the compatibility at every mass |
| G3 | durations per event | the split of a wait; N2 at `d = 1` | D-t, proved with the shape as a premise |
| G4 | information maps | full information gives G3 | form unchanged with world states as waypoints, proved (trial, 5.4) |
| G5 | continuous time, several robots | sure waits give G3 | two rules, proved on the rule; models [open] |
| G6 | weights on humans and actions | unit weights give G5 | (Split) at P; actions: proved on the kernel; on models the invariance only (trial) |

### 5.1 G1: acyclic graphs and B4

**Domain.** Round models whose graph is acyclic; a trajectory goal is a sequence of waypoints
(a path). **Compatibility.** The count at `s` is that of the unfolding (the tree of paths from
`s`). Since the unfolding of the future of `s` does not depend on the history, REC holds on the
graph and the form is N2 summed over successors, `V(s) = 1 + a^ζ Σ_{s′} q(s, s′)^ζ V(s′)`
(proved, wave 11, with the compatibility read as (CN1) on 𝒟₁: `firstTheoremCountGraphN2`).

**B4: which events enter a goal's sequence.** Suppose a chance event at `x`, with branches `y₁`,
`y₂` of probability ½, is skipped: the sequences after `x` do not record it, so a goal is reached
with the mixture of the branch probabilities. Case A: `y₁` reaches only the sequence `g`, `y₂` only
`g′`; case B: both reach only `g`. In both cases `V(y₁) = V(y₂)` and the pairs `(q, V)` agree, but
the terms of the goals after `x` sum to `2 (½)^ζ` in A and to 1 in B, times one discount. So REC
fails for `ζ ≠ 1` (proved, wave 11, for the count of goals as states, cases A and B as `forkChain`
and `diamondChain`: `stateGoalCountFailsREC`), and REC forces every chance event into the
sequence; for `ζ = 1` the mixture is linear and skipping is consistent. This confirms the
intuition recorded with question B4.

**Status of B4 for any goals (25 December 2026, wave 12, trial).** The claim that REC forces
every event into the sequence is proved in Lean without a choice of the goals
(`SafeAgents/Power/CountInfoB4.lean`; the definitions of the second item are for review). A count
that is N2 on the trees 𝒟₀ and meets (CN1) on 𝒟₁ is N2 on 𝒟₁ (`countGraphOfTree`). A count that may
read a choice of events, is N2 where every round is chosen and meets REC with one rule for all
choices, is N2 for every choice (`eventCount_eq_of_rec`). Not excluded: a recursion from chosen
event to chosen event in place of one from round to round.

### 5.2 G2: weights on states

**Domain.** As G1, with the weights `w = Ψ/p₀` of the Round model (`weight`, ruling 25).
**Compatibility.** Splitting a state of mass `p` into micro-states of masses `p_i` with the same
future, nature spreading by weight, leaves the count unchanged; this is (W2) of `weightTheorem`, and
(W1) is the normalisation at `p₀`. `weightTheorem` (`SafeAgents/Power/Axioms/Weight.lean`, proved)
gives `W(p) = (p/p₀)^(1 − ζ)` on `(0, 1]`, hence the kernel `w(s′)^(1−ζ) q(s, s′)^ζ` of N2-w
(proved, wave 11, with the shape in which (W2) is stated as an axiom, `AxiomG2Shape`:
`firstTheoremCountWeighted`; without the shape, from count axioms read on triples, false,
`not_firstTheoremCountWeightedAx`; with the compatibility at every mass proved,
`firstTheoremCountWeightedAll`, without (CW4) and (CW6)). With equal weights it is N2
(compatibility). Whether the root term carries `w(s)`: in the reading
`V(s) = W(Ψ(s)) + Σ_c (a q_c)^ζ V(c)` the split with a shared future forces `ζ = 1`
(`rootWeightSplit_exponent`, wave 11); the reading that scales the whole count by `w(s)^(1−ζ)` is
not REC on the triples for `ζ ≠ 1` (`not_scaledWeightCount_cw1`).

### 5.3 G3: durations

**Domain.** As G2, each event with a duration `d ≥ 0`; G3 lies in the SemiMarkov domain.
**Compatibility.** (a) Splitting a wait of `d₁ + d₂` at `s` into `s` (`d₁`) and a copy (`d₂`,
`q = 1`) leaves the count unchanged; (b) at `d = 1` the count is N2; (c) (R0): inserting an event of
duration 0 with `q = 1` changes nothing. With the shape `V(s) = c(d) + δ(d) Σ_c q_c^ζ V(c)` (REC,
unit weights), (a) gives `δ(d₁ + d₂) = δ(d₁) δ(d₂)` and `c(d₁ + d₂) = c(d₁) + δ(d₁) c(d₂)`, so by
Lemma D `δ(d) = a^(ζd)` and `c(d) = (1 − a^(ζd))/(1 − a^ζ)` with (b); (c) holds (`c(0) = 0`). This
is D-t; at `d = 1` it is N2 (proved on the rule of a state with `δ` monotone or antitone, wave 11:
`firstTheoremCountDuration`, `dtRule_unit`; on models: see the status paragraph below); on the
Tick domain only `d ∈ {0, 1}` occur.

**A second reading** [by hand]. The SemiMarkov sum form with singleton goals and `φ ∘ f⁻¹ = x^ζ`
gives the per-state count `V(s) = 1 + a^(ζd) Σ_c q_c^ζ V(c)`, which meets (b) but neither (a) nor
(c) (proved on the rule, wave 11: `perStateRule_unit`, `not_perStateRule_split`,
`not_perStateRule_zero`; the two counts agree exactly at `d = 1`, `dtRule_ne_perStateRule`; the
derivation from the sum form is not formalised): a split or an insertion adds a goal (of capability
`a^(d₁)`, or 1). Both are REC; they stand side by side (ruling 109). D-t is the sum form with each
goal `{g}` weighted by `c(d_g)`, `d_g` the duration of `g` [by hand].

**Status on models (wave 12, trial).** G3 is stated on SemiMarkov models with durations
(`SafeAgents/Power/CountSM.lean`; the definitions are for review): the model `SemiMarkovModel.ofDur
M d` (a model `M` of 𝒟₁ in which the round from `s` takes the fixed time `d(s) ≥ 0`; `d = 1` is
`SemiMarkovModel.ofRound M`), the domain 𝒟₃ (`durDagDomain`) and its part in which every terminal
state has the wait 1 (`durDagDomainT`: the game form never runs the wait of a terminal state), and
(a), (b), (c), the compatibility with G1 and the shape, in the reading on realised data of G0 to
G2 (`AxiomG3SplitSM`, `AxiomG3UnitSM`, `AxiomG3ZeroSM`, `AxiomG3CompatSM`, `G3ShapeWith`). Proved
in Lean (`Trial/Power/CountSMFirst.lean`: `firstTheoremCountSMT`, `firstTheoremCountSM`): the
compatibility with G1, the shape with `δ > 0` monotone or antitone, and (a), on either domain,
give N2 with some `a, ζ > 0` at unit waits, `δ(d) = a^(ζd)` and, for `a ≠ 1`,
`c(d) = (1 − a^(ζd))/(1 − a^ζ)`; for `a = 1` and `c` monotone, `c(d) = d`. (a) is read in the
chain of four states (`chain4Model`, `SafeAgents/Power/Axioms/CountSMChain.lean`) before a
successor of count 1 and before one of count `1 + a^ζ`. Left open here, and proved since
(`Trial/Power/CountSMUnique.lean`, `Trial/Power/CountSMReadings.lean`): that the exponent of the
shape is the `ζ` of N2 (a fan of two leaves with `q = ½`); D-t and the per-state count
as counts on models, with (a), (b), (c) for the first and the failure of (a) and (c) for the
second.

**Status on models, second part (25 December 2026, wave 12, trial).** The points left open above are
proved in Lean. (1) The exponent of the shape is the `ζ` of N2 (`shape_exponent`,
`Trial/Power/CountSMUnique.lean`; the cherry with the aim probabilities ½ and unit waits), and the
count itself is D-t: `firstTheoremCountSMFull` gives, from the compatibility with G1, the shape
with `δ > 0` monotone or antitone and (a), on the domain with terminal waits 1, a number `a > 0`
such that the count is `dtCount a ζ` on every model of the domain if `a ≠ 1`, and `dtCountOne ζ`
(`c(d) = d`, `δ = 1`) if `a = 1` and `c` is monotone. (2) D-t as a count on models meets the
compatibility, the shape, REC with the wait, (a) and (c) on 𝒟₃ (`dtCount_axioms`,
`Trial/Power/CountSMReadings.lean`), so the hypotheses are met together. (3) The per-state count
as a count on models meets the compatibility, hence (b), and REC with the wait
(`perStateCount_compat`, `perStateCount_shapeT`, `axiomCN1D_of_shape`), and fails (a) and (c) for
all `a`, `ζ` (`not_perStateCount_split`, `not_perStateCount_zero`); the two counts differ
(`dtCount_ne_perStateCount`). The premises that carry weight are the shape and the monotony of `δ`.

### 5.4 G4: partial observability

The aim probabilities `q` are those of the policy on information states, `π_h(b_h(x), g)`. If
Assumption T holds per information state, the recursion is unchanged and the form is that of G3
[a sketch]. [open]: whether the waypoints are world states or observed states; (C1) and REC are
the axioms at risk.

**Status on models (25 December 2026, wave 12, trial).** The models with durations get an
information map `b_h` for each human and one for the robot; menus, believed behaviour and the
robot's policy read them (`InfoModel`, `InfoAdm`, `Trial/Power/CountInfo.lean`; the definitions
are for review). Both readings of the waypoints are stated and proved in Lean.

* *World states.* REC on the world successors, or (C1) at unit waits, together with the agreement
  with G3 under full information, gives the count of the same model with full information
  (`infoCount_eq_of_rec`, `infoCount_eq_of_c1`); with the axioms of G3, the shape among them, it is
  D-t if `a ≠ 1` (`firstTheoremCountInfo`), and the axioms can be met together
  (`forgetInfo_axioms`). So the form is unchanged, and the information enters only through the
  policies.
* *Observed states*, at unit waits (`Trial/Power/CountInfoObs.lean`). The goals are the cells of
  `b_h`, a trajectory goal is a sequence of them, and the count is `Σ (a^k P(g₁ … g_k))^ζ`
  (`seqCount`). It meets (C1) and is N2 with full information (`seqCount_c1`, `seqCount_full`).
  For `a, ζ > 0` it meets REC on the world states if and only if `ζ = 1` (`seqCount_rec_iff`),
  and no count that is N2 with full information meets both (C1) and REC for `ζ ≠ 1`
  (`obsReadingExponentOne`): two hidden states behind one observation have the same count whether
  or not the human tells their successors apart, and the sequences differ.
* *Observed states, (C1) alone.* A count that is N2 with full information and meets (C1) on the
  observed sequences is `seqCount a ζ` in every admissible situation (`obsReadingC1`,
  `Trial/Power/CountInfoC1.lean`): the observed sequences are the paths of a tree with full
  information.
* *Observed states, REC alone.* A count that is N2 with full information and a function of the
  pairs (probability, count) of the world successors, as (CN1) asks, is `V(s) = 1 + Σ_c (a P(s →
  c | aim at the observation of c))^ζ V(c)` over the world successors (`obsReadingBlind`,
  `Trial/Power/CountInfoBlind.lean`): the paths of world states, although the goals are the
  observations. This count, `cellCount a ζ` (`Trial/Power/CountInfoCell.lean`), meets both axioms
  for every `ζ` (`cellCount_full`, `cellCount_rec`), is the only one that does for `a, ζ > 0`
  (`obsReadingRec`), and for `a > 0` meets (C1) on the observed sequences if and only if `ζ = 1`
  (`cellCount_c1_iff`).
* *Observed states, REC on beliefs.* For every `ζ > 0` the count of the observed sequences,
  `seqCount a ζ` (`beliefCount_pure`), meets the recursion of N2
  on the laws `μ` of the hidden state, `V(μ) = 1 + Σ_g (a q(μ, g))^ζ V(μ | g)`, with `q(μ, g)`
  the probability that `g` is observed next while the human aims at it (`beliefCount_rec`,
  `Trial/Power/CountInfoBelief.lean`).

So REC on the world states selects the world states as waypoints and (C1) on the observed
sequences selects the observed states; for `ζ ≠ 1` they exclude each other, and observed states
as waypoints need REC on beliefs. [open]: observed states with durations.

### 5.4a Events of different kinds within one model (question B4)

**Status (25 December 2026, wave 12, trial; the definitions are for review).** One model may hold
sub-rounds of one round, several robots, or events told apart by who decides. The kind of an event
is a label on the round from a state and an argument of the count (`KindCountObject`), not a part
of the model.

* *Sub-rounds.* `RoundModel.SubRounds M M' e S`: the model `M'` plays the rounds of `M` from the
  states of `S` in two sub-rounds (`Trial/Power/CountKindSplit.lean`). Let `q₁(y)` be the aim
  probability at the outcome `y` of the first sub-round and `u` the part of the wait `d` at the
  second. D-t gives both models the same count if `u = 0`, the aims agree and the successors
  record `y` (`dtCount_subRounds`). In general, at the same counts of the successors, the split
  round counts `a^(ζ(d − u)) c(u) (1 − Σ_y q₁(y)^ζ)` less than the whole one
  (`dtCount_subRound_defect`), so for `0 < a ≠ 1` and `ζ ≠ 0` it counts the same exactly if
  `u = 0` or `Σ_y q₁(y)^ζ = 1` (`dtCount_subRound_iff`). At unit waits N2 counts each `y` as a
  goal (`n2Count_subRound`).
* *Each condition is needed* [by hand; for the wait `dtCount_subRound_iff`]. Take `a = ½`, `ζ = 2`,
  `d = 1`, a chance event with two outcomes of probability ½ and then a sure step. The whole round
  counts 9/8. The split counts 9/8 with the wait at the first sub-round and 5/8 with the wait at
  the last; 3/2 if each outcome `y` can be brought about surely in `M'` only (the aims differ);
  9/8 against 5/4 for the whole round if both outcomes lead to one state (`y` is not recorded).
  N2 counts 37/32.
* *Kinds.* If every kind of event alone is counted as in G1 (`AxiomKindPure`) and REC holds with a
  rule for each kind (`AxiomRecKind`), then `V(s) = 1 + Σ_c (a_k q(s, c))^(ζ_k) V(c)`, `k` the kind
  of the round from `s` (`firstTheoremCountKindRule`): every event of every kind is a goal with the
  weight 1. (C1) on the labelled sequences (`AxiomC1Kind`) forces one exponent, and the converse
  holds (`firstTheoremCountKinds`, `kindCount_axioms`). The discounts `a_k` need not agree
  (`kindDiscounts_free`); for `a_k ≤ 1` they are durations of the kinds in the per-state reading
  of 5.3 (`kindCount_eq_perStateCount`). With one rule for all kinds a label has no effect
  (`eventCount_eq_of_rec`, 5.1).
* *Several robots that act at once* are one robot with joint actions and the product of the
  policies, and one event (`robotsCount_eq_n2`, `Trial/Power/CountKindRobots.lean`); robots that
  act one after the other are sub-rounds.

**Verdict table.** (K): each kind alone is counted as in G1; (REC): with a rule for each kind or
wait; (C1): on the labelled sequences; (a) and (R0) as in 5.3; (Sub): a round keeps its count when
it is played in two sub-rounds with the wait at the first, the aims agreeing and `y` recorded.
"h" means by hand; the other entries are proved, by the theorems named below the table.

| Treatment of the events | (K) | (REC) | (C1) | (a) | (R0) | (Sub) |
|---|---|---|---|---|---|---|
| 1. every event, weight 1 | yes | yes | yes | no | no | no |
| 2. no duration: merged with the next (D-t) | wait 1 only | yes | yes, h | yes | yes | yes |
| 3. chosen kinds, the others not recorded | no, h | no, h | on trees, h | h | h | yes, h |
| 4. own events only | no, h | no, h | on trees, h | h | h | yes, h |
| 5. a rule for each kind | yes | yes | only with one `ζ` | no | no | no |

* Row 1: `kindCount_axioms`; `not_perStateCount_split`, `not_perStateCount_zero`;
  `durShapeCount_subRound` and `n2Count_subRound` (the additional goals `y`).
* Row 2: `dtCount_axioms`, `dtCount_subRounds`. (K) at another wait fails [by hand]; (C1) holds if
  the sequence of a goal also records the wait of its end state [by hand].
* Rows 3 and 4 (4 is 3 with the kinds "own" and "others'"): `firstTheoremCountKindRule` proves that
  (K) and (REC) do not both hold. By hand both fail. On a kind left out alone the count is 1, which
  is not strictly increasing, (CN4). For (REC) with `ζ ≠ 1`: a chance event at `x` is left out, its
  branches `y₁`, `y₂` have probability ½, and from each a chosen event leads surely to an end
  state. For `a = ½`, `ζ = 2` the pairs at `x` are `(½, 5/4)` twice, and `V(x)` is 9/8 with two end
  states and 5/4 with a common one. (a) and (R0) are as in row 1 or 2, by the weight given to the
  chosen kinds. (Sub) holds if the first sub-round is the kind left out.
* Row 5: `kindCount_pure_eq` for (K), `kindCount_rec` for (REC), `kind_one_exponent` with
  `kindCount_axioms` for (C1); the last three entries are those of row 1,
  by `kindCount_eq_perStateCount`.

**What follows for decision 1** (events are waypoints, sub-moves never are, other agents' events
count for every human). *Other agents' events*: the axioms of G1 do not ask who decides; if they
hold for each kind alone and REC holds with a rule for each kind, every event counts, whoever
decides. *Sub-moves*: under D-t a sub-move adds nothing if no time passes between it and the end of
the round, the aims agree and later states record its outcome; if time passes after it, the state
in which it passes counts, unless `Σ_y q₁(y)^ζ = 1`. *Left to society* (rulings 108 and 109): the
discount of each kind, that is, how long its events are taken to last; the exponent `ζ`; and
whether an event of no duration counts, (K) for every kind, or does not, (R0): these two exclude
each other [by hand: a sure step of no duration to an end state counts `1 + a_k^ζ` or 1].

### 5.5 G5: continuous time, several robots

A random wait is a chance event followed by sure waits: the capability-based kernel
`(q E a^D)^ζ` and the event kernel `E a^(ζD)` differ for a non-degenerate `D` and `ζ ≠ 1`
(Jensen), as B4 does; the immediate term of a random wait is [open]. With several robots, `q` is
read under the profile of all AI players. Compatibility: on step paths with sure durations, G3.

**Status (24 December 2026, wave 12): proved on the rule of a state** (`Trial/Power/CountRand.lean`,
`CountRandCap.lean`, `CountRandSplit.lean`; the definitions are for review). With the compatibility
`AxiomG5Sure` (a sure wait gives D-t):

- (Chance), `AxiomG5Chance` (the count is the mean over the wait of the counts with the sure waits),
  characterises the event rule, with the kernel `E a^(ζD) q^ζ` and the immediate term
  `(1 − E a^(ζD))/(1 − a^ζ)` (`eventRule_of_axioms`, `eventRule_eq`). For `0 < a < 1` and `ζ > 0`
  the axiom that the count reads the wait only through `E a^(ζD)` (`AxiomG5CapZ`) does the same
  (`eventRule_of_capZ`).
- (Cap), `AxiomG5Cap` (the count reads the wait only through `E a^D`), characterises the capability
  rule for `0 < a < 1`, with the immediate term `(1 − (E a^D)^ζ)/(1 − a^ζ)`, which was open
  (`capRule_of_axioms`). With the immediate term of the event rule instead, (Cap) fails
  for `ζ ≠ 1` (`not_capMeanRule_cap`).
- Both rules meet the split of a random wait (`eventRule_split`, `capRule_split`), so the split does
  not separate them; at `ζ = 1` they agree, and (Sure), (Chance) and (Cap) together force `ζ = 1`
  (`g5_exponent_one`, for `0 < a < 1`, `ζ > 0`).

Open: models with random waits, and the definition of `q` with several robots on a model.

### 5.6 G6: weights on humans and on actions

Weights on humans enter at level P through (Split) (3.4), not in the count. Weights on actions
(D-a): the invariance under splitting an action, with the volumes of ruling 64; the exponent of `w`
is `1 − θζ` (status below), and the share exponent `θ` is [open].

**Status (24 December 2026, wave 12): proved on the kernel of one contribution**
(`Trial/Power/CountAct.lean`, the definitions for review; `SafeAgents/Power/Axioms/CountAct.lean`).
A goal "the action of volume `v`, then the state of mass `p`", aimed at with the discounted
probability `q`, contributes `W(v, p) q^ζ`. `AxiomG6ActSplit θ ζ W` splits an action into two copies
of volumes `v₁`, `v₂` with the same consequences, each reached with the probability
`q (vᵢ/(v₁ + v₂))^θ`. A weight that is not negative meets it exactly if `W(v) = c v^(1 − θζ)` on
`(0, 1]`, `c ≥ 0` (`actSplit_iff`). At `θ = 1`, the volumes of ruling 64, it is (W2) in the volume
(`actSplit_one_iff`), and with (W2) in the mass and the normalisation it forces the kernel
`(v p / p₀)^(1 − ζ) q^ζ` (`weightTheorem_two`, `actKernel_forced`), which at the unit volume is that
of G2 (`actKernel_unit`); at `θ = 0`, where a human can aim at a copy, the exponent is 1. Which `θ`
is meant is for the user. On models (trial): the count keeps its value when an action is split, for
every `θ` and positive aim probabilities, on one state (`actCount_splitAct`,
`Trial/Power/CountActModel.lean`) and at any action of a tree (`actTreeCount_of_split`,
`Trial/Power/CountActLink.lean`). With unit volumes it is `n2Count` on the tree of a Round model
(`actTreeCount_roundActTree`), for every `θ`; the readings `θ = 1` and `θ = 0` of the split exclude
each other for `ζ ≠ 0` (`actTreeCount_split_cross`). [open]: the characterisation on models,
random waits together with weights on actions, the weights on humans at P, several robots (the aim
probability with several robots, `jointAim`, is a definition for review).

## 6. Lean steps

Sizes are estimates, with the docstrings of ruling 102. Library unless marked (trial).

| Step | Declarations | Needs | Lines |
|---|---|---|---|
| Y1 | restriction maps `GACObject.onRound` to `LPObject.onRound`; agreement lemmas | – | 150 |
| Y2 | SemiMarkov gadgets (i) to (iv) of 2.4 with `_wf`, `_adm`, values | – | 450 |
| Y3 | Lemma M, Lemma D; the shift lemma on the whole line | – | 120 |
| Y4 | `SMFirstTheoremGAC` (S4) proof | Y2, Y3 | 500 |
| Y5 | `AxiomI3aSM`, `AxiomI7SSM`; statements `SMFirstTheoremIPSep`, `…IP` (trial) | – | 120 |
| Y6 | proofs of Y5; `FindingI6aPowerSM`, `FindingI6dPowerSM` | Y4, Y5 | 600 |
| Y7 | P readings (3.4); `SMFirstTheoremPOne`, `…PSum`, `…PMean…`, `…PWeighted` | Y6 | 550 |
| Y8 | `AxiomT2wEv` to `AxiomT7wEv`, `AxiomT8SCEv`, `AxiomT4aEv`; L readings per event | – | 280 |
| Y9 | `SMFirstTheoremTEvSC` (proof); X8 extended for `SMFirstTheoremTEv` | Y3, Y7, Y8 | 450 |
| Y10 | the six `SMFirstTheoremLEv…` | Y9 | 300 |
| Y11 | instant readings of T2 to T8 (statements only) | Y8 | 120 |
| J1 | the domain 𝒟₀: `SingletonTree` predicate, Assumption T, `aimProb` | – | 100 |
| J2 | `treeModel` from a labelled finite tree; `_wf`, `_tree`, realisation of any `q` | J1 | 250 |
| J3 | the profile recursion of 4.2 under `GACForm` | J1, J2 | 200 |
| J4 | (CN0) to (CN6) on `RoundCountObject`; the object `n2Count` and its axioms | J1 | 250 |
| J5 | `FirstTheoremCountTree` (4.3): `V_θ`, and N2 under (CN6) | J2, J4, Y3 | 400 |
| J6 | `CountCompatRound` (4.4) and consequences (a), (b) | J3, J5 | 350 |
| J7 | independence (4.5); product failure (4.6) | J5 | 250 |
| J8 | G1: unfolding, N2 on graphs; B4 counter-example | J5 | 250 |
| J9 | G2: N2-w through `weightTheorem` | J8 | 150 |
| J10 | G3: D-t from the split of a wait; the per-state reading beside it | J9, Y3 | 200 |

Total about 6 040 lines in 21 steps (SemiMarkov 3 640, step (g) 2 400). **Order.** Two
independent chains. The critical path is Y2, Y4, Y6, Y7, Y9, Y10 (about 2 850 lines), with Y3,
Y5 and Y8 beside it and Y1, Y11 aside. Step (g): J1, J2 and J4, J5, J6 (about 1 100 lines on its
longest path), then J3 for J6, and J7 to J10. J10 uses Lemma D of Y3 only.

**Status (18 December 2026, wave 10; steps Y1, Y5, Y7, Y8, Y11).** Statements, with few proofs.
`SafeAgents/Power/Axioms/OnRound.lean`: the restriction maps `GACObject.onRound` to
`LPObject.onRound`, read through the image of a Round model as a situation of the SemiMarkov domain
(`RoundModel.imageSit`), and the agreement lemmas `RoundModel.imageSit_capv` to
`RoundModel.imageSit_tpv` (proved; at level T under the hypothesis that the object reads only the
start states of the history). `SafeAgents/Power/Axioms/SMLevels.lean` and
`SafeAgents/Power/Axioms/SMLevelsT.lean`: the readings of 3.3 to 3.7 and the instant readings
`AxiomT1Inst` to `AxiomT7Inst` (the compositions of T8 are statements on the values of T and serve
both readings), with the forms and the sum per event `evDiscSum` (`evDiscSum_unit`,
`evDiscSum_zero_dur`, `evDiscSum_merge`, proved). `Trial/Power/SMLevels.lean`: the claims of 3.3 to
3.7, all [open], with the level-C readings at the end of the event (`AxiomC4tSMEnd`,
`AxiomC5aSMEnd`). Choices: (T8-S), (T8-SC), (L4-SC) and (L5-S) are read with a static second
component (`StaticPairSM`), as on the Round domain, beside the race readings `AxiomT8wEv` and
`AxiomL5wEv`. `SMFirstTheoremPWeighted` with (Split) is expected to fail [by hand]: the aggregate of
the form plus `sin(πW)`, `W` the total weight, meets its hypotheses; the repair
`SMFirstTheoremPWeightedScale` adds the scaling of the weights (`AxiomPWScaleSM`).
`SMFirstTheoremTEv` is not disproved yet: extending X8 needs objects for C, I and P that meet the
hypotheses on the SemiMarkov domain (step Y6) and lemmas on the plays of a race product with a
static component.

**Status (18 December 2026, wave 10; steps Y2, Y3, Y4).** `SMFirstTheoremGACEnd` is proved
(`smFirstTheoremGACEnd`, `SafeAgents/Power/Axioms/SMFirstGAC.lean`); its hypotheses Q1 for
lotteries and Q3 are not used. The proof follows the sketch of 3.2 with three changes. The function
`f` of the form is the inverse of the capability `K q 0` of a hit now with the probability `q`
(continuous and strictly increasing by (C5a) at the duration 0, 0 at 0 by (C2a), 1 at 1 by
(C3-t)), and (C4-t) at the duration 0 gives the mixture rule `f(C) = Σ p_i f(x_i)` directly. The
shift `f(K 1 (d + t)) = f(K 1 d) f(K 1 t)` comes from (C4-t) at the duration `d`, and Lemma D in
its multiplicative form (`lemmaD_mul`, monotone and positive) gives `a^t`. The induction of step
(4) is one mixture, since every law of a hitting time is that of a gadget of two levels. Y2:
`SafeAgents/Power/Axioms/SMGadgets.lean`, one family of two-level gadgets `SMGadget.sit` (a
chance event at `root` to the states `mid j`, each with one event to `goal j` or `dead j`),
members of the timed part (`SMGadget.sit_adm`) whose events end at start states
(`SMGadget.sit_eventsEndAtStart`); (i) to (iv) of 2.4 are instances. Y3:
`SafeAgents/Power/Axioms/LemmaMD.lean`: `lemmaM`, `lemmaD`, `lemmaD_mul`,
`additive_monotoneOn_linear` and the shift lemma on the whole line `shift_linear_line`, proved.
`TickFirstTheoremGACEnd` is proved the same way (`tickFirstTheoremGACEnd`,
`SafeAgents/Power/Axioms/TickFirstGAC.lean`; Q1 not used), in gadgets with chains of events of the
durations 0 and 1 (`TickGadget.sit`, `SafeAgents/Power/Axioms/TickFirstGACGadgets.lean`); the
shift is by one tick, so `a^n` follows by induction.

**Status (18 December 2026, wave 10; steps J1 to J4, statements of J5 to J8).** Library:
`SafeAgents/Power/Axioms/CountTree.lean` (J1, J4): `RoundModel.IsChild`, `children`,
`UniqueParent` (the reading of "tree-shaped": at most one predecessor per state),
`SingletonGoals`, `aimProb`, `AssumptionT` (for every robot policy), `singletonTreeDomain`;
`childPairs`, `CountRecAt`, `CountGoalsAt` and `AxiomCN0` to `AxiomCN6` in readings on realised
multisets, as `IPAt`; `n2Count` meets (CN0) to (CN6), `n2CountTheta` (CN0) to (CN5), proved.
`CountTreeModel.lean` (J2): `FinTree`, `FinTree.treeModel` with `treeModel_wf` and
`treeModel_singletonTree`; every family `q` is realised, except that an only child has
`q = 1` in 𝒟₀ (the step law is a probability on the successors). `CountTreeGAC.lean` (J3):
`GACFormWith`, `gacStep` (`ψ_q`), `gac_tree_self`, `gac_tree_off`, `gac_tree_child`, and
`gac_tree_fill` (the values below 1 fill `[0, F (f 1)]`), proved. `CountTreeIndep.lean`:
`countThetaFailsCN6` (4.5, first claim) and `chanceEventRecorded` (B4 at one chance event with
leaves as branches: the count is the same for every merging of the branches iff `ζ = 1`),
proved. Finding: in the readings on realised multisets (CN0) and (CN2) give (CN1)
(`axiomCN1_of_CN2`), so the second example of 4.5 meets (CN0) and (CN5) but not (CN2); its
claim needs a reading of (CN2) on the children of one model. Trial `Trial/Power/CountTree.lean`:
`FirstTheoremCountTree`, `FirstTheoremCountTreeN2`, `CountCompatRound`, `CountSquareIndep`,
`CountMixIndep`, `CountProdShort`, open in Lean.

**Status (18 December 2026, wave 11; sufficiency on the SemiMarkov domain).** Library:
`SafeAgents/Power/Axioms/SMSuffStatic.lean`, the race product with a static component
(`StaticPairSM`): the laws at `(u, x₂, fresh)` and `(·, x₂, in₁ none)` (`par_pre_static`,
`par_land_in₁`, `par_wp_in₁`), the closed policies (`par_closeWith_inl`), the moves lifted from
the first component (`parLift`, `par_expect_moveLaw_static`), the discount weights
(`par_weight_lift`), and the capability of a pair goal `(g₁, g₂)` at `(x₁, x₂, fresh)`: that of
`g₁` at `x₁` where `g₂` holds at `x₂`, else 0 (`par_gacBelow_static`, `par_gac_static`,
`par_capv_static`). `SMSuffI.lean`: `smLdSumIP C λ` (`I = λ ld Σ_g C_g`); with `levelCEndGAC ω`
it meets (I1a), (I2a), (I3a), (I4b), `SMIPLogForm` (`smLdSumIP_axiomsI`) and (I7-S)
(`smLdSumIP_axiomI7S`). `SMSuffP.lean`: `smWLogSumPP I κ ξ` (`P = −κ ld Σ_h w_h 2^(−ξ I_h)`)
meets (P1a), (P2a), (P3a) and the log-sum form (`smWLogSumPP_axiomsP`), (P1a) and (Split) for
weighted players, the continuity in a weight and the weighted form (`smWLogSumPP_axiomsW`),
(P8-S) where `I` meets (I7-S) (`smWLogSumPP_axiomP8S`) and (P5-SC) for
`smLdSumIP (levelCEndGAC ω) λ` (`smWLogSumPP_axiomP5SC`); one human of the power `λ` is realised
with every positive weight (`smWPPAt_witness`). Open: (P4a) for it, which needs
`SemiMarkovModel.domQB_addHuman_old` with the discount weights of `levelCEndGAC ω` and the laws
`SemiMarkovModel.WF`, which the hypotheses of `AxiomP4aSM` do not give; an object of level T.
`SMFirstTheoremPWeighted` is refuted up to (P4a) (`Trial/Power/SMCounter.lean`):
`not_smFirstTheoremPWeighted_of_witness` (any objects that meet its hypotheses and realise one
human with the weights 1, 2 and 1/2; the perturbed aggregate `PPObject.sinWeight`,
`SMSuffPW.lean`) and `not_smFirstTheoremPWeighted_of_P4a` (only (P4a) for the objects above
assumed). `SMFirstTheoremTEv`: X8 does not extend [a sketch]: the powers of one counted human
fill the line here, so (T8-S) asks of the outer function `Ψ` the shift identity
`Ψ(v + s ld k) = Ψ v + Ψ(s ld k)` on the whole line (`s = κ ξ λ`), which the kink fails
(`not_shift_firstTKink`) and which makes a continuous `Ψ` linear (`linear_of_shift_logb`,
`SMSuffT.lean`); the claim then appears to hold, with the proof of `firstTheoremTRoundSC`.

**Status (18 December 2026, wave 11; Y6 and the level I on the SemiMarkov domain).** The
readings of the level I (`SMIPAt`) range over every admissible situation of the SemiMarkov
domain, the axioms of the level C bind the capability on the timed part only (and its zeros
everywhere, (C2a)): where no time is in the state a realised profile can leave `[0, 1]`.
Library `SafeAgents/Power/Axioms/SMFirstIP.lean`: the gadget `SMLeak.sit` (one event, a wait
law as parameter; with the exponential wait `SMLeak.clock` no time is in the state), the leak
`SMLeak.leakC C₀` (`C₀` on the timed part, elsewhere 5 for a goal of probability 1 where every
goal has a positive probability, else the probability), which keeps (C1c), (C2a), (C3-t), (C4-t)
and (C5a) at the end of the event, and `SMLeak.leakI`; `SMLeak.exists_not_smIPSeparable` and
`SMLeak.exists_not_smIPLogForm` (the leak of any objects with the logarithmic form meets (I1a),
(I2a), (I3a), (I4b) and keeps (I7-S), without it), proved. Trial `Trial/Power/SMFirstIP.lean`:
`SMFirstTheoremIPSep` is false, given Q1 for sequences (`not_smFirstTheoremIPSep`), and
`SMFirstTheoremIP`, given Q1 for sequences, is false as soon
as some objects meet its hypotheses (`not_smFirstTheoremIP_of`) and holds only emptily
(`smFirstTheoremIP_iff`), proved; the repairs `SMFirstTheoremIPSepC01` and `SMFirstTheoremIPC01`
add (C01) (`AxiomC01SM`, the capability in `[0, 1]` on the whole domain), which the leak fails
(`SMLeak.not_axiomC01SM_leakC`), open. Library `SMFirstIPPow.lean` and trial
`Trial/Power/SMFirstIPPow.lean`: the sum form `SMIPSumForm` does not ask `f` increasing, so the
zero power has it with `f x = −(x − x²)²` and `F z = max z 0`, and meets (I6a) and (I6d)
emptily; `levelCEndGAC 1` has `SMGACPowForm` (`smGACPowForm_levelCEndGAC`) and realises every
`{y}`, `y ∈ (0, 1]`, with a fixed wait (`SMLeak.realise_single`). So `FindingI6dPowerSM` is false
(`not_findingI6dPowerSM`), and `FindingI6aPowerSM` is false if the realised profiles of
`levelCEndGAC 1` are closed under scaling (`not_findingI6aPowerSM_of`; that closure holds [by
hand], by a fixed wait before the start state), proved; the repairs `FindingI6aPowerSMMono` and
`FindingI6dPowerSMMono` add `StrictMonoOn f (Set.Icc 0 1)`, open. Y7 (the necessity claims
`SMFirstTheoremPOne`, `…PSum`, `…PMean`, `…PMeanNonneg`, `…PWeightedScale`): open; the leak does
not refute them [by hand], since (P1a) ties the aggregate to the individual powers, whose values
on the timed part already fill the line.

**Status (18 December 2026, wave 11; the restated claims (I6a), (I6d) and the zero power).** The
sum form (A-I) on the Tick domain (`TickIPSumForm`) does not ask `f` increasing either: the zero
power `SMLeak.zeroI` has it with `f x = −(x − x²)²` and `F z = max z 0` and meets (I6a) there
emptily (`SMLeak.tickIPSumForm_zeroI`, `SMLeak.axiomI6aTick_zeroI`); a gadget of the Tick domain
with the one goal `later` realises `{1}` for `levelCEndGAC 1` (`SMLeak.tick_realise_one`;
library `SafeAgents/Power/Axioms/SMFirstIPTick.lean`). At the start states `levelCEndGAC ω` is
`selCPaper ω`, so `levelCEndGAC 1` meets (CD-t) and (CF-t) on the timed part and (CD-t) and
(CD-tr) on the Tick domain, and has `TickGACPowForm` (now
`SafeAgents/Power/Axioms/I6VerdictsClaim.lean`). Verdicts there, proved: `FindingI6dPowerSMCDtEnd`
and `FindingI6dPowerSMCFtEnd` are false under Q1 for lotteries and Q3
(`not_findingI6dPowerSMCDtEnd`, `not_findingI6dPowerSMCFtEnd`); `FindingI6aPowerSMCDtEnd`,
`FindingI6aPowerSMCFtEnd`, `FindingI6aPowerWC`, `FindingI6aPowerWCCDtEnd` and
`FindingI6aPowerWCCDtrEnd` are false if the scaled profiles of `levelCEndGAC 1` are realised on the
domain (`ScaledRealisedSM`, `ScaledRealised`; expected to hold [by hand], unproved: it needs a wait
put before the start state of an arbitrary admissible situation). The repairs `…Mono` add
`StrictMonoOn f (Set.Icc 0 1)`, open. The claims of `Trial/Power/LevelCSelection.lean` read at the
start of the event hold emptily and are not touched. `SMZ2`, `TickZ2` and their restatements assume
(I5a), which the zero power fails wherever two profiles `{x, y} + r` and `{x − δ, y + δ} + r` with
`x < y` are realised [by hand]: not refuted by it, open. `SMFirstTheoremIPSepC01` and
`SMFirstTheoremIPC01`: open; the proof needs (i) a timed gadget with `n` goals realising every
profile in `[0, 1]^n` with a positive entry (the form `SMGACForm` of the level C turns the hitting
times into the capabilities), and (ii) the argument from Q1 for sequences on these profiles with a
common inner function across the sizes (the analogue of `ip7S_separable` without (I7-S)); with (C01)
and (C2a) no other profile is realised, so the leak does no harm. Y7 (`SMFirstTheoremPOne`, `…PSum`,
`…PMean`, `…PMeanNonneg`, `…PWeightedScale`): open, on top of these.

**Status (18 December 2026, wave 11; (P4a) on the SemiMarkov domain).** Library
`SafeAgents/Power/Axioms/SMLevelsWF.lean`: `AxiomP4aSMWF`, the reading (P4a) with the laws of
the models (`M.WF` of the old model and `(M.addHuman …).WF` of the model with the new human), weaker
than `AxiomP4aSM` (`axiomP4aSMWF_of_axiomP4aSM`). Of them the proof reads the laws of the forms
(the rank law and the chain rule of a round), the joint laws of the believed behaviour under the
old goals at the start of a round, and that no goal label is listed twice in the old model; not
the joint law without a goal or the laws of the waits. `SMSuffP4.lean`:
`SemiMarkovModel.addHuman_cap_old` (`domQB_addHuman_old` with the weight `δ` of the law of the
wait of every move, `δ` of no wait 1: the waits of the model with the new human read the old
humans' actions only), `addHuman_ipv_old` (the old humans keep their powers
`smLdSumIP (levelCEndGAC ω) λ`), and `smWLogSumPP_axiomP4aSMWF`: for `ξ > 0`
`smWLogSumPP (smLdSumIP (levelCEndGAC ω) λ) κ ξ` meets `AxiomP4aSMWF`, with the bound
`B = −(ld η)/ξ`, `η` the modulus of continuity of `−κ ld` at the old sum; and the transfer
`axiomP4aSMWF_sinWeight`. Trial `Trial/Power/SMCounterWF.lean`: `SMFirstTheoremPWeightedWF`
(the claim with `AxiomP4aSMWF`) gives `SMFirstTheoremPWeighted`
(`smFirstTheoremPWeighted_of_WF`) and is false given Q1 and Q3 (`not_smFirstTheoremPWeightedWF`),
proved; `SMFirstTheoremPWeightedScaleWF` gives `SMFirstTheoremPWeightedScale`
(`smFirstTheoremPWeightedScale_of_WF`), the claim open. (P4a) as read (`AxiomP4aSM`) for the same
objects: open; expected to hold [by hand], since an admissible situation plays the old humans'
marginals along the reachable rounds, but the chain rule of a round is proved from the laws of
the form (`RoundForm.domQB_gacBelow_round`), which admissibility does not give; no
counter-situation found.

**Status (18 December 2026, wave 11; steps J5 to J7).** The six claims of the trial
`Trial/Power/CountTree.lean` are proved and moved to the library; the trial file held nothing more
and was deleted on 26 December 2026. Library `SafeAgents/Power/Axioms/CountTreeTwo.lean`: two-level
tree models (`twoModel`) with their children, aim probabilities and goals, and the aim probability 1
of an only child in general models (`RoundModel.aimProb_only`). `CountTreeFirst.lean` (J5):
`FirstTheoremCountTree` ((CN0) to (CN5) on 𝒟₀ give `V = V_θ` with `a, ζ, θ > 0` on the admissible
pairs; `firstTheoremCountTree`) and `FirstTheoremCountTreeN2` (with (CN6), N2;
`firstTheoremCountTreeN2`): the realised rule is read off two-level tree models
(`countReal_gen`) and has the form `(a q)^ζ (θ + x − 1)` by the merge and exchange of leaves and
Lemma M (`countG_form`). `CountTreeCompat.lean` (J6): `CountCompatRound` with `countOfIP`, both
directions (`countCompatRound`). `CountTreeCompatTheta.lean`: the consequences (a) and (b) of
4.4 as `CountCompatCN5` (with (CN1) and (CN5) the count `2^(I/λ)` is `V_θ`; the local rule is
extended beyond `[0, 1]` and the first theorem applies; `countCompatCN5`) and `CountCompatTheta`
(if the count is `V_θ` with `(a, ζ′, θ)`, then `a = α`, `ζ′ = ζ` and `θ = c′ (f(1) − f(0))^ζ`;
`countCompatTheta`). `CountTreeExamples.lean` (J7): `CountSquareIndep`, `CountMixIndep` (as
stated: (CN0) and (CN5), not (CN1)) and `CountProdShort`, proved. The claim of 4.5 that the
second example also meets (CN2), (CN3) and continuity is false in the readings on realised
multisets, since there (CN0) and (CN2) give (CN1): `CountMixIndepNote`, disproved
(`not_countMixIndepNote`). Beside it, (CN2) on the children of one model, `AxiomCN2Cut`: in a
tree model whose state `x` has its children split into two parts of at least two children each,
`V(x) − 1` is the sum of `V(x) − 1` in the two trees with one part cut off (`FinTree.cutAt`).
`CountMixIndepCut`: the second example meets (CN0), (CN2) in this reading and (CN5), and fails
(CN1), proved (`countMixIndepCut`); so in this reading (CN1) does not follow from (CN0), (CN2)
and (CN5). (CN3) and continuity in a reading on one model are not stated. J8 (G1 and B4 on
graphs) is not started.

**Status (18 December 2026, wave 11; step J8).** Library
`SafeAgents/Power/Axioms/CountTreeCutReadings.lean`: beside `AxiomCN3` and `AxiomCN4Cont`, (CN3)
on one model, `AxiomCN3Cut` (in a tree model a child `c` of `x` with `q c = 0` beside at least
two other children adds nothing: cutting it off leaves `V(x)`), and the continuity on one model,
`AxiomCN4ContTree` (the count at a state of a tree model is continuous in the aim probabilities
`q ∈ [0, 1]^St`). `mixCount a` meets both (`mixCount_cn3Cut`, `mixCount_cn4ContTree`), so in
the readings on one model the second example of 4.5 meets (CN0), (CN2), (CN3), continuity and
(CN5) and fails (CN1): `CountMixIndepOne`, proved (`countMixIndepOne`). G1:
`SafeAgents/Power/Axioms/CountGraph.lean`: the domain 𝒟₁ of acyclic graphs,
`singletonDagDomain` (`RoundModel.SingletonDag`: 𝒟₀ without the condition of one predecessor;
𝒟₀ ⊆ 𝒟₁). The compatibility with the unfolding is read as (CN1) on 𝒟₁: the root of the
unfolding has the pairs `(q, V(c))` of the state. `FirstTheoremCountGraph`: (CN0) to (CN5) on
𝒟₁ give `V = V_θ` on 𝒟₁, summed over the successors of the graph, proved
(`firstTheoremCountGraph`: the first theorem on 𝒟₀, then induction on the rank with the
realisation of the pairs on 𝒟₀); `FirstTheoremCountGraphN2`: with (CN6), N2 on graphs,
`V(s) = 1 + a^ζ Σ_{s′} q(s, s′)^ζ V(s′)`, proved (`firstTheoremCountGraphN2`).
`CountGraphB4.lean`: chain models with a fixed law of the successors (`FinChain.chainModel`, in
𝒟₁), and the count of the goals as states, `stateGoalCount a ζ = Σ_g C(s, g)^ζ` with `C` the
probability of reaching the goal's state discounted by `a` per step. In the diamond (case B:
`0 → 1, 2` with `½` each, both `→ 3`) and the fork (case A: `→ 3` and `→ 4`) the pairs at `0`
are `(½, 1 + a^ζ)` twice, and the counts are `1 + 2 (a/2)^ζ + (a²)^ζ` and
`1 + 2 (a/2)^ζ + 2 (a²/2)^ζ`. `StateGoalCountFailsREC`: if this count meets (CN1) on 𝒟₁ then
`ζ = 1`, proved (`stateGoalCountFailsREC`); the count of the unfolding, `n2Count`, meets (CN1)
on 𝒟₁ (`n2Count_axioms`). The compatibility read on an explicit unfolding model (states as
paths) is not stated.

**Status (18 December 2026, wave 11; (C01) and the level I).** `SMFirstTheoremIPSepC01`, proved
(`smFirstTheoremIPSepC01`, `SafeAgents/Power/Axioms/SMIPC01Claim.lean`, moved from the trial with
its statement unchanged; that module enters `SafeAgents/Power.lean` once the trial copy is
gone). The argument is in `SMIPC01.lean`: a gadget (`SMIPC01Gadget.lean`) realises every profile
in `[0, 1]^n` with a positive entry on the timed part (`SMIPC01.realised_of_fill`); Q1 and U5 at
each size `n ≥ 3` and U4 give one generator `f` at level one (profiles `1 ::ₘ x`); (I3a), with a
padded 0 replaced by 1, compares any two such profiles (`SMIPC01.phi_lt_iff`), without (I7-S);
(C01) and (C2a) make every realised profile of this kind. Without (C01) the separable form
holds on the realised profiles in `[0, 1]` (`SMIPC01.separable_on_unit`). The hypotheses are
met, so the claim does not hold emptily (`SMIPC01.exists_axiomsSepC01`, `SMIPC01Tame.lean`:
`levelCEndGAC 1` where the time is in the state, the capped probability elsewhere).
`SMFirstTheoremIPC01` stays open: (I7-S) speaks only of admissible race products, and none is
constructed. Beside it, `SMFirstTheoremIPC01Static` adds `SMStaticMultiples` (static race
products realise `m`, `k` ones and `k • m` together) and is proved (`smFirstTheoremIPC01Static`;
the log form by Q3 from `F (k u) = F u + F k`, the convexity on `[0, 1]` by F7 from (I5a));
`smFirstTheoremIPC01_of_staticMultiples` in a trial file. Y7: the variants with
(C01) of `SMFirstTheoremPOne`, `…PSum`, `…PMean`, `…PMeanNonneg` and `…PWeightedScale` are
stated in a trial file, open then (all five are proved since,
`SafeAgents/Power/Axioms/SMFirstP…Claim.lean`), as the claims, which the leak does not reach;
both need static race products ((I7-S), (P8-S), (P5-S), (P5-SC)), `…PSum` and the weighted
claim also the bystanders of (P4a).

**Status (18 December 2026, wave 11; steps J9, J10).** G2: library
`SafeAgents/Power/Axioms/CountWeighted.lean`. The mass of a state is its weight in the model's
`weight` (`RoundModel.mass`); 𝒟₂ (`weightedDagDomain`) is 𝒟₁ with the masses in `(0, 1]`. N2-w
is `n2WeightCount a ζ p₀`, `V(s) = 1 + Σ_c (Ψ(c)/p₀)^(1−ζ) (a q_c)^ζ V(c)`. The axioms:
`AxiomG2Compat` (the compatibility axiom: on the models of 𝒟₂ with equal masses `p₀` the count is
a count of G1, one that meets (CN0) to (CN6) on 𝒟₁), `AxiomG2Shape` (on 𝒟₂ the count is N2 for
some `a > 0` and `ζ` with a factor `W(Ψ(c)) ≥ 0` of each successor's term, the form in which
(W2) is stated), and `AxiomG2Split` (splitting a successor of mass `p₁ + p₂` into two of masses
`p₁`, `p₂` with the same count, reached with `q p_i/(p₁ + p₂)`, leaves the count; read on the
realised triples `(Ψ(c), q_c, V(c))`). `FirstTheoremCountWeighted`: the three give N2-w on 𝒟₂
for some `a, ζ > 0`, proved (`firstTheoremCountWeighted`): the split is the binary (W2) for `W`
(`axiomW2Binary_of_split`, realised in tree models with masses), `firstTheoremCountGraphN2`
gives N2 with equal masses, hence `W(p₀) > 0` and the exponent of G1, and `weightTheorem_binary`
gives `W(p) = W(p₀) (p/p₀)^(1−ζ)`. N2-w meets the three axioms (`n2WeightCount_compat`,
`n2WeightCount_shape`, `n2WeightCount_split`); with equal masses it is N2
(`n2WeightCount_unit`). The [open] point of 5.2: in the reading in which each goal carries the
weight of its own mass, `V(s) = W(Ψ(s)) + Σ_c (a q_c)^ζ V(c)`, the split with a shared future
forces `ζ = 1` (`RootWeightSplit`, `rootWeightSplit_exponent`; a constant weight meets it at
`ζ = 1`, `rootWeightSplit_const`); the reading that scales the whole count by `w(s)^(1−ζ)` is
not stated. G3: library `SafeAgents/Power/Axioms/CountDuration.lean`, in the note's reading on
the rule of a state, `c(d) + δ(d) Σ q^ζ x` (`durRule`); SemiMarkov models with durations are
not built. (a) `AxiomG3Split`, (b) `AxiomG3Unit` (at `d = 1` the rule is `n2Rule`), (c)
`AxiomG3Zero`. `FirstTheoremCountDuration`: (a) and (b), with `δ > 0` monotone or antitone,
give D-t, `δ(d) = a^(ζd)` and `c(d) = (1 − a^(ζd))/(1 − a^ζ)` for `0 < a ≠ 1`, `ζ > 0`, proved
(`firstTheoremCountDuration`, by `lemmaD_mul` and `lemmaD`); for `a = 1` with `c` monotone,
`δ = 1` and `c(d) = d` (`durationCount_one`). D-t (`dtRule`) meets (a), (b) and (c)
(`dtRule_split`, `dtRule_unit`, `dtRule_zero`), and at `d = 1` it is N2. The per-state reading
(`perStateRule`, `1 + a^(ζd) Σ q^ζ V(c)`, taken from the note, not derived from the SemiMarkov
sum form) meets (b) (`perStateRule_unit`) and fails (a) and (c) (`not_perStateRule_split`,
`not_perStateRule_zero`); its count equals that of D-t exactly at `d = 1`
(`dtRule_ne_perStateRule`).

**Status (18 December 2026, wave 11; G2 from count axioms).** Library
`SafeAgents/Power/Axioms/CountWeightedAx.lean`, the variant of 5.2 without the shape (ruling 112).
Read on 𝒟₂, (CN0) stands as it is. (CN1) to (CN4) and (CN6) on the pairs `(q, V(c))` would keep
the masses out, which N2-w needs, so they are read on the triples `(Ψ(c), q_c, V(c))`
(`AxiomCW1` to `AxiomCW4`, `AxiomCW6`). (CN5) on all of 𝒟₂ fails for N2-w when `ζ ≠ 1`
(`not_n2WeightCount_cn5`), so it is read on the models with equal masses `p₀`
(`eqMassDomain`). `FirstTheoremCountWeightedAx`: these axioms, the compatibility axiom and the
split axiom give N2-w on 𝒟₂. It is false (`not_firstTheoremCountWeightedAx`). The counter-object
`n2WeightPlusCount` is N2-w with the extra term `max(q − w(c), 0) V(c)`; it meets every hypothesis
(`n2WeightPlusCount_compat`, `n2WeightPlusCount_split`, `n2WeightPlusCount_axiomsW`) and is N2-w
for no `a′ > 0`, `ζ′` (`n2WeightPlusCount_ne`). The axioms fix the term of a successor only where
`q ≤ w(c)`: equal masses `p₀` fix it at `w = 1`, and the split keeps the ratio `q/w`. What closes
the gap is the shape (`firstTheoremCountWeighted`). In count terms, the candidate is the
compatibility at every mass, `AxiomG2CompatAll` (with equal masses `p`, for every `p ∈ (0, 1]`,
the count is a count of G1). N2-w meets it (`n2WeightCount_compatAll`), and the counter-object
fails it (`not_n2WeightPlusCount_compatAll`). The claim with it, `FirstTheoremCountWeightedAll`,
is stated and open. The root term scaled by `w(s)^(1−ζ)` (`scaledWeightCount`, beside
`RootWeightSplit`) is N2 with equal masses `p₀` (`scaledWeightCount_unit`,
`scaledWeightCount_compat`). For `ζ ≠ 1` its count depends on the mass of the state itself, so it
is not REC on the triples (`not_scaledWeightCount_cw1`).

**Status (18 December 2026, wave 11; static race products, Y7).** Admissible static race
products are built (`SafeAgents/Power/Axioms/SMIPC01Race.lean`): the gadget of
`SMIPC01Gadget.lean` raced with a static situation `SMIPC01.stat k` (one state, `k` goals that
hold there, no events, so every move of the product is a move of the gadget and the fresh pairs
are start states); `SMIPC01.race_parAdm`, `SMIPC01.race_staticPair`. Every capability object with
`SMGACForm` and values in `[0, 1]` on the timed part has static multiples
(`smStaticMultiples`), so `SMFirstTheoremIPC01` is proved (`smFirstTheoremIPC01`,
`SafeAgents/Power/Axioms/SMIPC01LogClaim.lean`, moved from the trial with its statement
unchanged; the module enters `SafeAgents/Power.lean` once the trial copy is gone). Without (C01)
the level I has the logarithmic form on the filled profiles, those of the timed part included
(`SMIPC01.logForm_filled`, `SafeAgents/Power/Axioms/SMFirstPOne.lean`). Y7: `SMFirstTheoremPOne`
is proved, and with it its variant with (C01), which is not used (`smFirstTheoremPOne`,
`smFirstTheoremPOneC01`, `SafeAgents/Power/Axioms/SMFirstPOneClaim.lean`, moved likewise): the
gadget realises every real power of one human, the static pair `SMIPC01.racePair` with (I7-S),
(P8-S) and (P1a) gives `F (x + λ ld k) = F x + F (λ ld k)` for the aggregate `F` of one human, and
(P2a) with the shift lemma on the whole line (`shift_linear_line`) makes `F` linear
(`SMIPC01.one_linear`). `…PSum`, `…PMean`, `…PMeanNonneg`, `…PWeightedScale` and their variants
with (C01) stay open: they need realisations of profiles of several humans on the SemiMarkov
domain (the gadget has one counted human, and the race product counts those of its first
component only), and `…PSum` and the weighted claim the bystanders of (P4a); `AxiomP4aSM` asks
no laws of the models (`SemiMarkovModel.addHuman`), and whether any aggregate meets it is open
(`AxiomP4aSMWF` is met by `smWLogSumPP`, `SMSuffP4.lean`).

**Status (18 December 2026, wave 11; G2 with compatibility at every mass).** Library
`SafeAgents/Power/Axioms/CountWeightedAll.lean`. `FirstTheoremCountWeightedAll` is proved
(`firstTheoremCountWeightedAll`). The proof does not use (CW4) or (CW6): the compatibility at
every mass, the split, (CN0) on 𝒟₂ and (CW1) to (CW3) give N2-w on 𝒟₂
(`countWeighted_of_compatAll`). The route is the one of the earlier paragraph: G1 at each mass
class, then the split. At each mass `p ∈ (0, 1]` the count is N2 with some `A(p), Z(p) > 0`
(`CountN2Family`, `countN2Family_of_compatAll`). The realisation is the weighted analogue of
`countReal_gen`: two-level tree models with masses, the leaves below each child of the child's own
mass (`twoMass`, `twoW_child_val`, `twoW_real`). It realises every multiset of at least two
triples with `p ∈ (0, 1]`, `q ∈ [0, 1]`, `x ≥ 1` (`countRecW_real`). The decomposition of G1,
read on the triples, then gives the local rule `V(s) = 1 + Σ_c (A(Ψ(c)) q_c)^Z(Ψ(c)) V(c)` on 𝒟₂
(`countRecW_decomp`, `localRuleW_of`). The split at `q = 1, ½, ¼` makes `Z` the same at every
mass (`termW_split`, `exponentW_split`, `exponentW_const`). So the count has the shape of G2 with
`W(p) = A(p)^ζ` and `a = 1`, and `firstTheoremCountWeighted` gives N2-w. This settles the point.
Under the split and the readings on triples, the count is N2-w on 𝒟₂ exactly when the
compatibility holds at every mass (the converse is `n2WeightCount_compatAll`). The compatibility at
`p₀` alone is not enough (`not_firstTheoremCountWeightedAx`).

**Status (18 December 2026, wave 11; several counted humans, Y7).** Library
`SafeAgents/Power/Axioms/SMMultiGadget.lean`: the gadget `SMMulti.sit` with `N` counted humans
and two roots, admissible (`SMMulti.sit_adm`), realises at each root any capabilities in
`[0, 1]` with a positive one per human (`SMMulti.realise_sit`). `SMMultiRace.lean`: the static
situation `SMMulti.statN N k` (each human in `k` goals at its one state, `SMMulti.statN_goalCount`,
capability 1, `SMMulti.statN_capv`) and the race product, admissible (`SMMulti.race_parAdm`,
`SMMulti.raceFresh_adm`), a static pair at both roots (`SMMulti.race_staticPair`).
`SMFirstPMean.lean`: `SMMulti.multiPair` (two real profiles of one size `N ≥ 1` at the two roots,
and their shifts by `λ ld k` in the race product, by (I7-S), all realised with unit weights), the
analytic steps on the whole line (`pLine_formAbove`: `pRound_logMean` applied to the aggregate
shifted by `c`; `pLine_logMean`: the rates agree, `pRound_xi_unique`), and
`SMMulti.logMeanForm`. `SMFirstPMeanClaim.lean`: `SMFirstTheoremPMean`,
`SMFirstTheoremPMeanNonneg` and their variants with (C01) moved verbatim and proved
(`smFirstTheoremPMean`, `smFirstTheoremPMeanNonneg`, `smFirstTheoremPMeanC01`,
`smFirstTheoremPMeanNonnegC01`); (C01) is not used. A result that differs between the domains:
every real power is realised here, so (P7a) is not idle (its witness `x₁` becomes `x₁ + c ≥ 0`
after the shift). `SMSuffPMean.lean`: the hypotheses are met together (`exists_axiomsPMean`, with
the log-mean aggregate `smLogMeanPP` and the witnesses `0` and `1 / ξ` of (P7a)); those of the
sum form with (P4a) on well-formed models too (`exists_axiomsPSumWF`). Trial
file: `SMFirstTheoremPSumWF`, which gives `SMFirstTheoremPSum`. Open then (proved since,
`SafeAgents/Power/Axioms/SMFirstPSumClaim.lean`, `SMFirstPWScaleClaim.lean`): `SMFirstTheoremPSum`,
`…PSumWF`, `…PWeightedScale` (and `…WF`, `…C01`), since (P4a) speaks of the situations `M.sit πr πh`
of models `SemiMarkovModel` with a bystander `M.addHuman …`, and the gadgets are timed situations of
another form; whether any aggregate meets `AxiomP4aSM` (no laws of the models) is open; the
hypotheses of the variants with (C01) of the mean form are not shown to be met together ((C01) with
(I7-S)).

**Status (18 December 2026, wave 11; step Y9, level T per event).** Library
`SafeAgents/Power/Axioms/SMFirstTEvCore.lean`, the analytic core: a function `Φ` of the lists of
event pairs that plays can give (`EvValid`: durations not negative, the last pair of duration 1)
that meets (T0-w), the merge, (T2-w), (T3-w), (T5-w), (T6-w) on these lists and the shift
`Φ (ps + c₀ ld j) = Φ ps + Φ [(c₀ ld j, 1)]` for `j ≥ 1` (`FirstTEvHyp`) is, under Q1 for
sequences, `s · (−ld Σ_k γ^(t_k − t_0) [d_k] 2^(−η P_k)) / η` with `s > 0`, `γ ∈ (0, 1)`,
`η ≠ 0` (`firstTEv_core`), and `η > 0` under (T4a) (`firstTEv_core_T4a`). The route differs from
the sketch of Section 3.5 at the durations. The Round core (`firstTSC_core`) gives the form on
unit durations; (T5-w) reduces `Φ` to a map `Θ_d` of the first pair and the value of the rest;
`Θ_d` is periodic under the shifts `c₀ ld j`, continuous, and the values `c₀ (ld k − ld N)` are
dense, so it commutes with every real shift; in the weights, `K_d(a, m) = 2^(−η Θ_d)`, the merge
gives `K_(d + d′) = K_d ∘ K_(d′)`, and (T3-w) between `(x, h) (y, h) (z, 1)` and
`(u, 2h) (z, 1)` makes `K_h` affine when `K_(2h)` is (`evAffine_of_comp`); dyadic induction and
the continuity in `d` give `K_d(a, m) = [d] a + γ^d m` (`FirstTEvUnit.K_eq`).
`SMFirstTEvForm.lean`: the hypotheses of the core are met (`firstTEvHyp_evCE`: the form with any
`γ ∈ (0, 1)`, `η > 0`, `c₀ > 0`). `SMFirstTEv.lean`, the bridge: the lists of plays are valid,
since `Timed` makes the times along a play weakly increasing (`smTPAtEv_valid`); with the
realisation hypothesis `SMEvRealisation P` (every valid list realised at a play of a situation
with one counted human that is the first component of a static pair, the second component of
the list `[(c₀ ld j, 1)]`, and the race product realising the shifted list), (T1-w), (T0-w), the
merge, (T2-w), (T3-w), (T5-w), (T6-w), (T8-S) per event and Q1 give the second or the third
form, and the third under (T4a-Ev) (`smTEv_forms_of_realisation`). Trial
`Trial/Power/SMFirstTEv.lean`: `SMEvRealisationClaim` [open] (the hypotheses of
`SMFirstTheoremPOne` give `SMEvRealisation P`) gives both claims
(`smFirstTheoremTEv_of_realisation`, `smFirstTheoremTEvSC_of_realisation`). No P-level form is
used, nor (P3a), (P4a), (P5-SC), (T7-w) or (T8-SC-Ev): the two claims have one proof, (P4a) does
not block them, and they are open only through the realisation, which needs a gadget with one
counted human whose plays carry prescribed durations and values of `P` at their states, raced
with `SMIPC01.stat k`. Neither claim is refuted: a counter-model would have to fail the
realisation.

**Status (18 December 2026, wave 11; the log-sum forms, ruling 112).** `SMFirstTheoremPSum`,
`SMFirstTheoremPWeightedScale` and their variants with (P4a) on the well-formed models and with
(C01) are proved. No counter-object exists: (P4a) binds only the situations `M.sit πr πh` of the
models `SemiMarkovModel`, but that suffices. Library
`SafeAgents/Power/Axioms/SMFirstPSumModel.lean`: the models with one terminal state in every goal
(`SMLat.latModel`) are well-formed and their situations admissible; by (C3t) every capability
there is 1, so the powers are `λ ld (#goals)` and these models realise the profiles of whole goal
counts `{λ ld j : j ≥ 1}`, with a bystander of power `λ ld k` added by `addHuman`
(`SMLat.latAdd`, which keeps the old behaviour). (P4a) on the well-formed models gives the limit
of `Φ = ppF I P` at those profiles (`SMLat.latLimAt`).
`SMFirstPSumLat.lean`: the Round steps of `pRound_logSum` run with that limit at the profiles of
whole goal counts only (`pLat_formN`, `pLat_descentAt`); (P5-SC), whose shifts by `λ ld k` reach
such profiles from near any profile (`pLat_approx`), and the continuity of (P2a) carry the form
to every profile in `[0, ∞)` (`pLat_dense`), then to all reals (`pLatLine_logSum`); together
`SMLat.logSumForm`. `SMFirstPWScale.lean`: the gadget of several humans with other positive
weights (`SMWLat.wsit`) is admissible and its capabilities do not read the weights, so every
non-empty weighted profile with positive weights is realised (`SMWLat.realise`), those with unit
weights also with unit weights. (Split) carries the log-sum form to whole weights, the scaling by
a whole `q` against `{(1, 0)}` to the weights with a common denominator, and the continuity in a
weight, one entry at a time, to all positive weights (`SMWLat.weightedForm`). The claims, with
their statements, are in `SMFirstPSumClaim.lean` and `SMFirstPWScaleClaim.lean`. (C01) is not
used. Whether plain (P4a), on all models, is met together with the other hypotheses is open; it
does not bear on these claims. Also open: whether the hypotheses of `SMFirstTheoremPMeanC01` are
met together.

**Status (18 December 2026, wave 11; step Y9 completed, the realisation per event).**
`SMEvRealisationClaim` (trial `Trial/Power/SMFirstTEv.lean`) stays [open] and is expected to be
false [by hand]: it asks the race product `σ₁.par σ₂ μ κ` to be admissible, with weak coverage at
every state of `parStart`, the phases `pend₁` and `pend₂` included; with a static second
component a state `(x₁, x₂, pend₁ p)` with a draw `p` that `x₁` does not charge has no move, so
`x₁` must lie in a target of the counted human, who then has a capability 1 there, and lists with
a negative first value are not expected to be realised. The repair (ruling 112), library
`SafeAgents/Power/Axioms/SMFirstTEvFresh.lean`: `SMEvRealisationFresh P` reads the race product
at its fresh pairs of start states (`TimedSit.parFresh`, as `SMIPC01.raceFresh`); its values of
P and T are those of `σ₁.par σ₂ μ κ`, so (T8-S) applies unchanged and the forms follow as before
(`smTEv_forms_of_realisationFresh`). The repair is proved under the hypotheses of
`SMFirstTheoremPOne`, with `c₀ = κ λ` (`SMEvChain.smEvRealisationFresh`; library
`SMEvChainWorld.lean`, `SMEvChainLaws.lean`, `SMEvChainRace.lean`, `SMEvChainPlay.lean`,
`SMEvChainReal.lean`). The witness for `qs ++ [(y, 1)]` is a chain of states `x 0, …, x n`
(`n = qs.length`) with one counted human; the play runs along the chain with the durations of
`qs`, and from `x k` the goal state `g k` of the link `k`, the target of `N` goals, is reached
after a time `d k + D k`. With `f(capv) = E a^hit` (`smFirstTheoremGACEnd`) the capability at
`x k` is `c k` on the goals of the link `k` and 0 on the others (`SMEvChain.capv_x`), so the
aggregate there is `κ λ ld (N φ(c k))` (`SMIPC01.logForm_filled`, `SMIPC01.one_linear`); one `N`
and capabilities `c k` below those that the durations allow give the prescribed values
(`SMEvChain.exists_params`). The race product with `SMIPC01.stat j` has `j` copies of each goal
with the same capability (`SMEvChain.race_capv`, through a bound `SMEvChain.par_capv_le` that
needs the times only at the start pair), which adds `κ λ ld j`; its play is the lift of the play
of the chain (`SMEvChain.parLiftHist`). Library `SMFirstTEvClaim.lean`: `SMFirstTheoremTEvSC`
and `SMFirstTheoremTEv`, moved with their statements unchanged, are [proved]
(`smFirstTheoremTEvSC`, `smFirstTheoremTEv`), and so is the repaired claim
`SMEvRealisationFreshClaim` (`smEvRealisationFreshClaim`); (P3a), (P4a), (P5-SC), (T7-w) and
(T8-SC) are not used. `SMFirstTEvCore.lean` is split into `SMFirstTEvBase.lean`,
`SMFirstTEvPair.lean` and `SMFirstTEvCore.lean`, with the names unchanged. Open: a refutation of
`SMEvRealisationClaim` in Lean, which needs a model of the hypotheses of `SMFirstTheoremPOne`.

**Status (18 December 2026, wave 11; plain (P4a) and the non-emptiness of the sum forms).**
Library `SafeAgents/Power/Axioms/SMSuffP4Plain.lean`: the weighted log-sum aggregate meets plain
(P4a) (`smWLogSumPP_axiomP4aSM`, `ξ > 0`), on every model with admissible situations and without
the laws of the models. A round is compared sub-move by sub-move. The old humans' conditional
laws read the old marginal only (`SMP4.condNext_eq`), and the new human's has the mass 1 at a
valid draw, since the aimed policy is a policy at the draws (`SMP4.condNext_mass_one`). The
transition and the wait after it read the old humans' actions only. So the old humans keep their
capabilities and powers (`SMP4.cap_old`, `SMP4.ipv_old`), with induction on the rank of the model
and on the humans still to move. The hypotheses of `SMFirstTheoremPSum` are met together
(`exists_axiomsPSum`), and with `smWLogSumPP_axiomPWScale` (the change is `−κ ld c`) those of
`SMFirstTheoremPWeightedScale` (`exists_axiomsPWScale`). `SMFirstTheoremPWeighted` is refuted
outright under Q1 and Q3 (trial `Trial/Power/SMCounterP4.lean`, `not_smFirstTheoremPWeighted`,
from `not_smFirstTheoremPWeighted_of_P4a`). Library `SMSuffPMeanC01.lean`: the hypotheses of
`SMFirstTheoremPMeanC01` and `SMFirstTheoremPMeanNonnegC01` are met together
(`SMPMeanC01.exists_axiomsPMeanC01`) by `tameC (levelCEndGAC 1)` and the log-mean aggregate of
`smLdSumIP` of it. On realised profiles that power is `logSumI` of the capability, and on the
timed part it is the power of `levelCEndGAC 1`, so (I7-S) and (P5-S) pass. Open: whether the
hypotheses of the (C01) variants of the sum forms are met together; it needs plain (P4a) with
`tameC`.

**Status (18 December 2026, wave 11; the sum forms with (C01), and the operations of the
level C).** Library `SafeAgents/Power/Axioms/SMSuffPSumC01.lean`: the hypotheses of
`SMFirstTheoremPSumC01` and `SMFirstTheoremPWeightedScaleC01` are met together
(`SMPSumC01.exists_axiomsPSumC01`, `SMPSumC01.exists_axiomsPWScaleC01`). The capability is
`SMPSumC01.fitC (levelCEndGAC 1)`, which is `tameC` where the time is in the state. At the start
states of an admissible situation it reads only the probability and the value of
`levelCEndGAC 1` (`SMPSumC01.capv_fitC_start`). Adding a human keeps both (`SMP4.cap_old`), so
plain (P4a) holds (`SMPSumC01.axiomP4aSM_smWLogSumPP_of_old`); the rest is as for `tameC`.
Libraries `LevelCOpsAdm.lean`, `LevelCOpsAdmSM.lean` and the two `…Claim.lean`: admissibility
does not give the laws `M.WF` (`TickModel.not_levelCAdmGivesWF`, a goal label listed twice).
It gives the three laws that the image reads: those of the form, the conditional laws at the
draws, and the clock or the waits along the valid rounds (`…levelCAdm_laws_of_adm`). With
these, the delay, the risk of failure and the wait of a random duration keep admissibility
(`SemiMarkovModel.delay_timedSit_adm`, `SemiMarkovModel.failRisk_timedSit_adm` and the Tick
statements, moved from the trial).
**Status (18 December 2026, wave 11; `SMEvRealisationClaim` refuted, and Y10).** Trial
`Trial/Power/SMFirstTEv.lean`: `SMEvRealisationClaim` is false under Q1 and Q3
(`not_smEvRealisationClaim`). The objects `levelCEndGAC 1`, `smLdSumIP (levelCEndGAC 1) 1` and
`smWLogSumPP (smLdSumIP (levelCEndGAC 1) 1) 1 1` meet its hypotheses, and the list
`[(−1, 1), (−1, 1), (−1, 1)]` with `j = 1` is not realised. The claim asks weak coverage of the race
product at the states `(x₁, x₂, pend₁ p)` of `parStart`, which have no move when `x₁` does not
charge `p`, and no goal of the counted human holds at a start state of negative aggregate (library
`SafeAgents/Power/Axioms/SMParJunk.lean`: `TimedSit.charges_of_parAdm`,
`SemiMarkovSit.ppv_nonneg_of_target`). Y10: the six claims `SMFirstTheoremLEv…` are proved and moved
to `SafeAgents/Power/Axioms/SMFirstLEvClaim.lean`. The abstract core of the level L is
`SafeAgents/Power/Axioms/FirstLCore.lean` (`LCore.forms_pos`, `LCore.forms_RA`, `LCore.forms_T4`):
for a relation between laws and values, (L1a), (L2a), (L3c), (L4a), every lottery on ℝ realised,
`Ψ δ_0 = 0` and the shift equation of the static components with some `c > 0` give the three forms.
On the SemiMarkov domain (`SafeAgents/Power/Axioms/SMFirstLGadget.lean`) the gadget `SMIPC01.sit`
with the duration `log_a f(c j)` at `mid j` and `N` goals that hold at the leaves gives T along the
branch `j` the value `SMLGadget.Forms.tv N (c j)`; these values fill `(−∞, λ_T η κ λ ld N]`
(`SMLGadget.Forms.tv_ivt`), so every lottery is realised (`SMLGadget.realise`). The race product
with `SMIPC01.stat k`, read at its fresh pairs of start states, has `N k` goals and the same plays
(`TimedSit.par_expect_plainLaw_static`, `SafeAgents/Power/Axioms/SMStaticLaw.lean`), which shifts
the value by `λ_T η κ λ ld k` (`SMLGadget.Forms.tv_mul`); (L5-S) then gives the shift equation
(`SMLGadget.lHyp`). No variant with fresh readings is needed: `StaticPairSM` asks `ParAdm`, which is
weak coverage at `parFreshStart`. (L4-SC) and (T8-SC) are not used.

**Status (18 December 2026, wave 11; the level L per event is not vacuous, and Y11).** Library
`SafeAgents/Power/Axioms/SMExistsL.lean`: the hypotheses on the objects of the six claims
`SMFirstTheoremLEv…` are met together (`exists_axiomsLEv`, `exists_axiomsLEvRA`,
`exists_axiomsLEvT4`, `exists_axiomsLEvSC`, `exists_axiomsLEvSCRA`, `exists_axiomsLEvSCT4`; all of
them at once, with the third form of Proposition 6, `exists_axiomsLEvAll`). So none of the six is
vacuous, and no `not_…` claim is needed. The objects are `levelCEndGAC 1`,
`smLdSumIP (levelCEndGAC 1) 1` and `smWLogSumPP (smLdSumIP (levelCEndGAC 1) 1) 1 1`, as in
`exists_axiomsPSum`; `T = smEvTP P 1 (1/2) 1`, the third form of Proposition 5 per event, with the
durations read from the holds of the waypoint moves (`SafeAgents/Power/Axioms/SMExistsTEv.lean`; on
timed plays its pairs are `eventPairs`, `smEvPairsW_eq`); and `L = smEvLP T 1 1`, `−ld E 2^(−T)`
under the plain law (`SafeAgents/Power/Axioms/SMExistsLEv.lean`). (T8-S) and (T8-SC)
(`SafeAgents/Power/Axioms/SMExistsTPar.lean`): a play of the product with a static component from
the fresh pair is the lift of a play of the first component (`TimedSit.par_isPlay_static`). Its
start states keep the times of the first component, and P along the lift is moved by `κ ξ I(x₂)`
(`TimedSit.ppv_par_staticLe`, where the time of `x₂` is not after that of the state), so T is moved
by `λ η κ ξ I(x₂)` (`TimedSit.tpv_par_lift`). (L5-S) and (L4-SC): the law of T at the fresh pair is
the law at `x₁` moved by the same amount, for every rank of `x₂` (`TimedSit.valueLaw_par_lift`, with
`EventGameForm.levelCRt_pathLaw_fuel`). The continuity on bounded laws uses `smLawNear_expect`
(`SafeAgents/Power/Axioms/SMLawNear.lean`, the argument of `FirstLNec.lean` made public). Y11: the
instant readings of (T1) to (T7) are `AxiomT1Inst` to `AxiomT7Inst` (wave 10); the compositions of
(T8) read only the values of T and serve both readings, so no statement is added. Library
`SafeAgents/Power/Axioms/SMInstStep.lean`: the agreement on step paths of 3.6 is the closed claim
`SMInstStepAgreement`, proved (`smInstStepAgreement`). For `0 < γ < 1`, segments of lengths
`d_k ≥ 0` and a last value `y`, the integral `∫_0^∞ γ^u 2^(−η p(u)) du` along the step path `p`
(`stepPath`) is `(1 − γ)/ln(1/γ)` times `evDiscSum` of the pairs `(2^(−η z_k), d_k)` and
`(2^(−η y)/(1 − γ), 1)`. With the weight 1 at the end, as in the sum per event of a play, it fails
(`not_smInstStepAgreementPlain`). Open: the instant forms of T and their first theorem, and the link
from `InstPath` to the step paths of plays.

**Status (18 December 2026, wave 11; Y6, round 7 of S3SH: the scaled profiles, the repairs with
`f` increasing).** The scaled profiles of `levelCEndGAC 1` are realised on both domains, for every
`I` (`SMScaled.scaledRealisedSM_levelCEndGAC`, `SafeAgents/Power/Axioms/SMScaledReal.lean`;
`TickScaled.scaledRealised_levelCEndGAC`, `SafeAgents/Power/Axioms/TickScaledReal.lean`). The
proof puts no wait before the given situation; it realises the scaled profile afresh. On the
SemiMarkov domain a wait with a cut clock at `root` has the discount weight `W > 1`
(`SMScaled.discount_cutLaw`) and multiplies the timed profile `p / W` by `W`, so every profile
with entries `≥ 0` and one positive is realised. On the Tick domain a gadget over coins realises
every profile in `[0, 1]ⁿ` with a positive entry. So the conditional refutations hold outright:
`not_findingI6aPowerSM` (now `SafeAgents/Power/Axioms/SMFirstIPPowClaim.lean`), and
`not_findingI6aPowerWC`,
`not_findingI6aPowerSMCDtEnd`, `not_findingI6aPowerSMCFtEnd`, `not_findingI6aPowerWCCDtEnd`,
`not_findingI6aPowerWCCDtrEnd` (now `SafeAgents/Power/Axioms/I6VerdictsClaim.lean`).
Eight of the nine repairs with `f` strictly increasing on `[0, 1]` are proved.
`FindingI6aPowerSMMono` and `FindingI6dPowerSMMono` follow by `SMPowMono.power_of_i6a` and
`SMPowMono.power_of_i6d` (`SafeAgents/Power/Axioms/SMPowMono.lean`): on a gadget with a sure wait
before an event with two ends, the pairs at `mid ()` and their scalings at `root` give the strict
order kept under every `c ∈ (0, 1)`. Continuity then gives the Jensen equalities, and F2 and F3 the
power (`SMPowMono.power_of_scale`, `SafeAgents/Power/Axioms/SMPowMonoScale.lean`); for (I6d) a third
goal with the target `root` is the own goal. The four restatements with (CD-t) or (CF-t) follow
through `smFirstTheoremGACPowEnd` and `smFirstTheoremGACIdEnd`. `FindingI6aPowerWCMono` follows by
`TickPowMono.power_of_i6a` (`SafeAgents/Power/Axioms/TickPowMono.lean`). There the profile is
`k · {x} + m · {1}` at `node false 0`, and the random wait at `root` scales it by any `c ∈ (0, 1)`.
(I6a) gives `f (c x) = f c / f 1 · f x` through the rationals, and `FindingI6aPowerWCCDtrEndMono`
follows from it. Open then, and proved in wave 12 (last status of this section):
`FindingI6aPowerWCCDtEndMono`. Under its log-periodic `C` (`not_tickFirstTheoremGACPowEnd`) a random
wait need not scale every capability alike. (I5a): the zero power fails it for `levelCEndGAC 1` on
both domains (`SMScaled.not_axiomI5aSM_zeroI`, `TickScaled.not_axiomI5aTick_zeroI`; the profiles
`{1/4, 1/2}` and `{1/8, 5/8}`), so the counter-model does not touch `SMZ2`, `TickZ2` and their
restatements read at the end of the event, which stay open; the restatements read at the start of
the event hold emptily (`smZ2CDt`, `smZ2CFt`, `tickZ2CDt`, `tickZ2CDtr`).

**Status (18 December 2026, wave 11; the instant path of a play and the instant forms of T, ruling
112).** Library `SafeAgents/Power/Axioms/SMInstPath.lean`: for an admissible timed situation and a
play with the event pairs `qs ++ [(y, 1)]`, the instant path is `stepPath qs y` exactly when every
age before the end is exposed by some split (`TimedSit.StepExposed`), every split shows at each age
P at the last start state at or before that age (`TimedSit.StepConstant`), and P at the end state is
`y` (`TimedSit.instPath_stepPath_iff`). The end state lies inside the last event, at the time of the
last start state (`TimedSit.time_endState`), and need not be a start state. So the link of 3.6 with
the constancy only, `SMInstPathStepClaim`, is false (`not_smInstPathStepClaim`): the chain
`SMEvChain.sit` of length 0 ends its play at `z`, and an aggregate that tells the terminal states
apart (`terminalPP`) is 0 at `x 0` and 1 at `z`. With P at the end state added,
`SMInstPathStepEndClaim` is equivalent to the exposure of every age of every play by some split
(`SMSplitExposure`, `smInstPathStepEndClaim_iff`). Both are now proved in
`SafeAgents/Power/Axioms/SMSplitExposure*.lean`: the explicit refinement of every straddling event
exposes each age, and the equivalence gives the path claim. This proves the current existential
`SplitOf` formulation. The split uses a universal unit-weight goal record, and `SplitOf` does not
couple its humans' goals to the original ones; a stronger intended formulation with that coupling
is not established by this construction (stated since and, repaired, proved: the statuses of wave
12 at the end of this section). With the exposure assumed directly,
the path claim was already available as `SMInstPathStepExposed` (`smInstPathStepExposed`). Library
`SafeAgents/Power/Axioms/SMInstSums.lean`: the two readings of the end are `instSum` (`ln(1/γ)
∫_0^∞`, the end weight `1/(1 − γ)`) and `instEndSum` (`ln(1/γ)/(1 − γ) ∫_0^(D+1)`, the end value
held one unit of time after the duration `D`, the end weight 1); both are `2^(−η y)` on a play with
one start state. On a step path the second is the sum per event of its pairs (`instEndSum_stepPath`)
and the first is that sum with the segments scaled by `1 − γ` (`instSum_stepPath`); they agree when
the durations are 0, and the first is smaller once one is positive (`instSum_lt_instEndSum`).
Library `SafeAgents/Power/Axioms/SMInstForms.lean`: step plays (`SMTPAtStep`, the plays whose
instant path is the step path of their event pairs) and the forms on step plays and on all plays
with an instant path, for both end weights (`SMTPSecondFormStep` to `SMTPThirdFormInstEnd`; the
latter give the former, `smTPStepForms_of_inst`). With the end weight 1 the first theorem on step
plays follows from the one per event: `SMFirstTheoremTStepEnd`, proved (`smFirstTheoremTStepEnd`).
With the end weight `1/(1 − γ)`, `SMFirstTheoremTStep` was open (proved in wave 12, last status of
this section). With the parameters of the form with the end weight 1 it holds exactly when every
step play has the duration 0 (`SMStepZero`, `smTPStepSum_iff`), and under `SMStepZero` it is proved
(`SMFirstTheoremTStepZero`, `smFirstTheoremTStepZero`); positive durations make the two instant
sums differ. Under the instant readings, `SMFirstTheoremTInst` and `SMFirstTheoremTInstEnd` were
open at that time (disproved in wave 12, last status of this section). Their hypotheses are those
of `SMFirstTheoremTEv` on C, I and P, `AxiomT1Inst` to `AxiomT7Inst` without (T4a), and (T8-S).
Split exposure no longer blocks these claims: every age is exposed and `SMInstPathStepEndClaim`
holds. The first-theorem claims `SMFirstTheoremTInst` and `SMFirstTheoremTInstEnd` remain in
`Trial/Power/SMInstClaims.lean`; the two path claims and their equivalence are in the library.

**Status (21 December 2026, wave 11; S3SH round 8 (a), the I6 closure in the library).**
The no-`sorry` trial closure of the proved I6 claims moved to the library without a change of
statement: `PaperGAC.lean` (`paperGAC`); `LevelCSelectionForms.lean` (the power and identity
forms, the wait and risk relations, the selection axioms, `selCPaper` and the supporting lemmas,
and the original three I6 claims); `LevelCEndClaims.lean` (the three proved first theorems with
the steps read at the end of the event, the six settled restated I6 claims, and
`smGACPowForm_of_smGACIdForm`); `SMFirstIPPowClaim.lean` (the two outright refutations and the
two monotone repairs); `I6VerdictsClaim.lean` (the supporting lemmas, the outright restated
refutations, and the six proved monotone repairs there). Seventy-nine declarations were checked
verbatim against the base; only status comments changed afterwards. The trial copies are removed,
and only `FindingI6aPowerWCCDtEndMono` of these claims remained open in the trial (proved in wave
12, below). The full `SafeAgents.Power`, `Trial` and `Audit` build passed with
standard axioms only (12198 `SafeAgents`, 3820 `Trial` declarations). The full gate is GATE-OK;
focused `check.sh`, `check_cites` (121 citations in 45 documents), `check_sources` (216 files) and
`check_argdocs` (0 of 156 arguments without an entry) passed as well.

**Status (24 December 2026, wave 12): the split coupled with goals; Q3 proved.** The relation
`TimedSit.GoalSplitOf` (`Trial/Power/SMSplitGoal.lean`, for review) strengthens `SplitOf`: the split
carries the counted humans, the relevant humans, the weights, the goals with their volumes and the
targets at the old states; the targets and the relevant humans at the new states are free. The two
claims read with it verbatim, `SMGoalSplitExposure` and `SMGoalInstPathStepEndClaim`, are false
(`not_SMGoalSplitExposure`, `not_SMGoalInstPathStepEndClaim`): the exposure asks a split with unit
weights and the coupling keeps the weights, so the chain of one link of duration 1 with the weight 2
has none. The repairs restricted to situations with unit weights, `SMGoalSplitExposureUnit` and
`SMGoalInstPathStepEndClaimUnit`, were open here and are proved since (second round, below). Q3
(`AdditiveOuter`) is a theorem
(`additiveOuter_holds`, `SafeAgents/Axiomatics/ClassicalProofs.lean`), so every result of this note
"under Q3" holds without it; four of them are restated so in
`SafeAgents/Power/Axioms/UncondQ3.lean` (`logMeanForm_uncond`, `logSumForm_uncond`,
`weightedForm_uncond`, `separable_of_C01_uncond`). Of Q1, the form for
lotteries is a theorem since (`quasiArithRepLottery_holds`), and since 25 December the form for
sequences too (`quasiArithRepSeq_holds`).

**Status (24 December 2026, wave 12, second round).**

- *Q2.* `InvariantGeneratorShift` is a theorem too (`invariantGeneratorShift_holds`,
  `SafeAgents/Axiomatics/ClassicalProofsShift.lean`; the continuity of `f` is not used), so the
  claims of the level L that take it hold without it; the statements keep it as a named argument.
  Five Round theorems of the level L are restated without it in
  `SafeAgents/Power/Axioms/UncondQ2.lean` (`firstL_forms_uncond` and four others).
- *(I6a) with increasing `f`.* `FindingI6aPowerWCCDtEndMono` is proved
  (`findingI6aPowerWCCDtEndMono`, `SafeAgents/Power/Axioms/I6aMonoClaim.lean`). (I6a) on states does
  not ask for a wait, so the scaled profile is realised afresh in a gadget with a side branch. The
  level C at the end of the event, the sum form with `f` strictly increasing and (I6a) suffice
  (`I6aMono.power_of_levelC`); Q1, (CD-t) and `ScaledRealised` are not used. Some objects meet the
  hypotheses, here and for the other repairs on (I6a) on both domains (`exists_tick_hypotheses`,
  `exists_sm_hypotheses`, `SafeAgents/Power/Axioms/I6aMonoWitness.lean`): `levelCEndGAC 1` with a
  power of the sum of its capabilities. So the findings are not empty.
- *(M7), (I6n) against (I2a).* Proved on both domains in two repaired forms: with the profiles
  `{1, 1, 0}`, `{1, 0, 0}`, `{1, 0}` that the argument reads also assumed realised
  (`findingI6nI2aSMZero`, `findingI6nI2aTickZero`), and for every capability of the power form with
  no profile assumed (`findingI6nI2aSMPow`, `findingI6nI2aTickPow`). The original claims
  `FindingI6nI2aSM` and `FindingI6nI2aTick`, which do not ask that these profiles are realised, are
  false (`not_FindingI6nI2aSM`, `not_FindingI6nI2aTick`, `Trial/Power/I6nI2aNot.lean`).
- *The split coupled with goals.* The repairs with and without unit weights, and with no goal at a
  new state, stand side by side in `Trial/Power/SMSplitGoalUnit.lean`; all eight are proved
  (`Trial/Power/SMSplitGoalVerdict.lean`). The split with the record of the humans pulled back
  (`SMSplitGoal.gsit`, `Trial/Power/SMSplitGoalSit.lean`) is a strict goal-coupled split, and the
  exposure follows from its weak coverage (`SMSplitGoal.goalSplitCoverage`,
  `Trial/Power/SMSplitGoalGac.lean`).

**Status (25 December 2026, wave 12): the level T under the instant reading speaks of plays of the
duration 0 only** (`SafeAgents/Power/Axioms/SMInstTZero.lean`, `SMInstTEnd.lean`). The path of P
along a play (`InstPath`) asks that all admissible splits of waits with unit weights agree, and a
split (`TimedSit.SplitOf`) leaves the counted humans and their goals free. So under (C2a), (C3-t),
(I2a) and (P2a) no play of a positive duration has an instant path (`TimedSit.not_instPath_of_pos`):
two situations that differ in the record only are splits of each other and have different
aggregates.

- *Step plays.* `SMFirstTheoremTStep` (end weight `1/(1 − γ)`) is proved (`smFirstTheoremTStep`),
  only because under its axioms every step play has the duration 0 (`smStepZero_of_axioms`). The
  hypotheses of `SMFirstTheoremTStepEnd` are the same, so that theorem says nothing about plays of a
  positive duration either.
- *All plays with an instant path.* `SMFirstTheoremTInst` and `SMFirstTheoremTInstEnd` are disproved
  (`not_SMFirstTheoremTInst`, `not_SMFirstTheoremTInstEnd`). On the plays that remain the four
  instant forms are one statement, `T = κ P(end state)` with `κ > 0` (`smTPInstForms_iff`), but the
  instant axioms only say that T is a strictly increasing and continuous function of P at the end
  state (`axiomT1Inst_iff`, `axiomT2Inst_iff`; the others follow from these), and (T8-S) speaks of
  one counted human, where this P is not negative. So `T = min(P, 2P)` meets them all, and (T4a)
  (`SMInstT.exists_axiomsTInst_not_linear`): one human with two attained goals has P = 1 and T = 1,
  two humans with one attained goal each have P = −1 and T = −2. By hand: (T8-SC) excludes this T;
  whether it suffices is open.
- *Splits that keep more* (for review, `Trial/Power/SMInstTCoupled.lean`). With `GoalSplitOf` alone
  a play of a positive duration can still have no path (`TimedSit.not_instPathBy_goalUnit`). Two
  stricter splits: new states have the goals of the state whose wait they divide (`heldUnit`; an
  example of duration 1 has a path, `TimedSit.exists_instPathBy_heldUnit`), or besides reveal
  nothing about the coming event (`quietUnit`: the path is then the power while nothing has
  happened yet). Open: whether every play has a path under `quietUnit`, and the first theorem.
- *What would say more.* A split that also carries the counted humans and their goals
  (`TimedSit.GoalSplitOf`, the two statuses of 24 December). No axiom of the level T is stated with
  it.

## 7. Points for the user

Only what is hard to reverse (ruling 112); the claims above are to be proved or disproved, and
the readings stand side by side.

**1. On which objects does step (g) live in Lean?** G0 to G2 are Round models; G3 and G5 leave
the Round domain. Options: (a) `RoundCountObject` on Round models for G0 to G2, and `CountObject`
on the general layer from G3, linked by the restriction maps of Y1; (b) `CountObject` on the
general layer from G0, 𝒟₀ being a class of SemiMarkov situations that are Round images;
(c) a separate type of labelled trees, mapped into models. Default: (a): it reuses the Round
realisation lemmas and keeps decision 16 (a) visible, each step with its own uniqueness proof.
The trial of G3 uses a further form, a count on SemiMarkov models (`SMCountObject`,
`SafeAgents/Power/CountSM.lean`), for review.

**2. B4: does every event enter a trajectory goal's sequence?** REC forces it for `ζ ≠ 1` (5.1),
and (I5) with (I6) gives `ζ > 1`. The definition of a trajectory goal is used by every later step.
Options: (a) every event enters, REC kept; (b) only events that the human aims at or observes
enter, REC dropped at the others; (c) both as candidates, with (b) failing REC as a finding.
Default: (a), which is the intuition recorded with B4.
